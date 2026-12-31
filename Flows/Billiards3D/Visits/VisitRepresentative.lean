import Flows.Billiards3D.Visits.VisitChain
import Flows.Billiards3D.Exchange.Back

/-! # VisitRepresentative -/

open Billiard3D MeasureTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {f : E3 × E3 → ℝ} {C : ℝ} {m : ℕ}

/-- The chosen representative is the section point
of a single translate of the orbit. -/
theorem representative (hT : T.FiniteHorizon) (w : Orbit T) :
    ∃ v, lift (w.point (periodic hT) 0) = (w.translate v).atSection 0 := by
  obtain ⟨v,hv⟩ := recover hT w 0
  refine ⟨v,?_⟩
  rw [Orbit.shifted _ hT,show (w.translate v).col 0 = tshift v (w.col 0) from rfl,
    ← hv,collisionAt,flow0_flow0,neg_add_cancel,flow0_zero']

/-- Integrate a function of the chosen representative
against the image measure. Periodicity is needed only at regular
section points. -/
theorem section_integral (hT : T.FiniteHorizon) (hf : Measurable f)
    (h : ∀ (w : Orbit T) (v : Fin 3 → ℤ), f ((w.translate v).atSection 0) = f (w.atSection 0)) :
    (∫⁻ p, ENNReal.ofReal (f (lift p)) ∂flat (periodic hT)) =
      ∫⁻ x, ENNReal.ofReal (f x) ∂T.muFlat (offset T) := by
  have hm : Measurable (T.flow (offset T)) :=
    (flow_meas T).comp (measurable_const.prodMk measurable_id)
  have hl : Measurable (fun p : Phase T => ENNReal.ofReal (f (lift p))) :=
    (hf.comp (lift_meas T)).ennreal_ofReal
  rw [flat,Table.muFlat,Measure.map_map (periodic hT).borel hm,
    lintegral_map hl ((periodic hT).borel.comp hm),lintegral_map hf.ennreal_ofReal hm]
  apply lintegral_congr_ae
  filter_upwards [ae_orbit hT] with x hx
  obtain ⟨w,rfl⟩ := hx
  change ENNReal.ofReal (f (lift (w.point (periodic hT) 0))) =
    ENNReal.ofReal (f (w.atSection 0))
  obtain ⟨v,hv⟩ := representative hT w
  rw [hv,h]

/-- A lattice translation preserves every factor in
the forward and reverse angle products. -/
theorem Orbit.angle_translation (w : Orbit T) (v : Fin 3 → ℤ) (m : ℕ) :
    (w.translate v).angles m = w.angles m ∧
    (w.translate v).rev.angles m = w.rev.angles m := by
  have hc (i : ℤ) : (w.translate v).cosine i = w.cosine i := by
    rw [cosine,normal,translate_radial,radius,translate_ball]
    rfl
  unfold angles
  simp only [cosine_rev,hc,and_self]

end Flows.Billiards3D.Section

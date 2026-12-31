import Flows.Billiards3D.ExchangeDensity.GuardEvent
import Flows.Billiards3D.Exchange.Splice

/-! # Squared margin failure on the shifted section
The proof of translation invariance adapts Exchange.Splice.translate_far.
-/
open Set Billiard3D MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {T : Table} {w : Orbit T} {s : ℝ}
local notation "X" => E3 × E3

open GuardChart

def flightBad (T : Table) (s : ℝ) : Set X :=
  {x | ∃ w : Orbit T, w.atSection 0 = x ∧ ¬ Margins w 0 s}

theorem margin_zero (w : Orbit T) (s : ℝ) :
    w.col 0 ∈ interval T 0 1 0 s ↔ Margins w 0 s := by
  rw [interval_iff]
  constructor
  · intro h
    simpa [scale] using h 0 (by simp)
  · intro h i hi
    have : i = 0 := by simp only [mem_Ico] at hi; omega
    simpa [this,scale] using h

theorem flightBad_eq (hT : T.FiniteHorizon) (s : ℝ) :
    flightBad T s = flow0 (-(offset T)) ⁻¹' (clearBoth T \ interval T 0 1 0 s) := by
  ext x
  constructor
  · rintro ⟨w,rfl,h⟩
    rw [mem_preimage,w.shifted hT,flow0_flow0,add_neg_cancel,flow0_zero']
    exact ⟨orbit_clear w,mt (margin_zero w s).mp h⟩
  · rintro ⟨hc,h⟩
    obtain ⟨w,hw⟩ := (clear_iff hT _).mp hc
    refine ⟨w,by rw [w.shifted hT,hw,flow0_flow0,neg_add_cancel,flow0_zero'],?_⟩
    rw [← margin_zero w,hw]
    exact h

theorem flightBad_meas (hT : T.FiniteHorizon) (s : ℝ) : MeasurableSet (flightBad T s) := by
  rw [flightBad_eq hT]
  exact ((clear_meas hT).diff (interval_meas _ _ _ _ _)).preimage (continuous_flow0 _).measurable

theorem atSection_bad (hT : T.FiniteHorizon) (w : Orbit T) (s : ℝ) :
    w.atSection 0 ∈ flightBad T s ↔ ¬ Margins w 0 s := by
  rw [flightBad_eq hT,mem_preimage,w.shifted hT,flow0_flow0,add_neg_cancel,
    flow0_zero',mem_sdiff,margin_zero,and_iff_right (orbit_clear w)]

theorem translate_margins (v : Fin 3 → ℤ) {i : ℤ} (h : Margins w i s) :
    Margins (w.translate v) i s := by
  have e (j : ℤ) : (w.translate v).radius j = w.radius j ∧
      (w.translate v).cosine j = w.cosine j := by
    rw [Orbit.cosine,Orbit.normal,Orbit.translate_radial,Orbit.radius,Orbit.translate_ball]
    exact ⟨rfl,rfl⟩
  constructor
  · rw [(e i).1,(e i).2]; exact h.start
  · rw [(e _).1,(e _).2]; exact h.finish
  intro z ha hb t ht
  let y : Label T := (z.1,z.2-v)
  have hz : Orbit.move v y = z := by simp [Orbit.move,y]
  rw [Orbit.translate_ball] at ha hb
  have h₁ : y ≠ w.ball i := fun he => ha (hz.symm.trans (congrArg (Orbit.move v) he))
  have h₂ : y ≠ w.ball (i+1) := fun he => hb (hz.symm.trans (congrArg (Orbit.move v) he))
  change t ∈ Icc 0 (T.tau1 (tshift v (w.col i))) at ht
  rw [Table.tau1_tshift] at ht
  rw [← hz]
  change s ≤ ‖(flow0 t (tshift v (w.col i))).1 - T.ctr y.1 (y.2+v)‖^2 - T.radius y.1^2
  rw [Table.flow0_tshift]
  change s ≤ ‖(flow0 t (w.col i)).1 + lattice v - T.ctr y.1 (y.2+v)‖^2 - T.radius y.1^2
  rw [Table.tshift_sub_ctr]
  exact h.third y h₁ h₂ t ht

theorem flightBad_periodic (hT : T.FiniteHorizon) (s : ℝ) : IsPeriodic (flightBad T s) := by
  have aux (v : Fin 3 → ℤ) (x : X) (hx : x ∈ flightBad T s) : tshift v x ∈ flightBad T s := by
    obtain ⟨w,rfl,h⟩ := hx
    refine ⟨w.translate v,?_,fun hw => h ?_⟩
    · rw [Orbit.shifted _ hT,w.shifted hT,← Table.flow0_tshift]; rfl
    rw [← margin_zero]
    have hy := (margin_zero _ _).mpr (translate_margins (-v) hw)
    change tshift (-v) (tshift v (w.col 0)) ∈ _ at hy
    simpa [tshift,add_assoc,← lattice_add,lattice_zero] using hy
  intro v x
  exact ⟨fun h => by simpa [tshift,add_assoc,← lattice_add,lattice_zero] using aux (-v) _ h,aux v x⟩

end Flows.Billiards3D.Section.Polygon
end

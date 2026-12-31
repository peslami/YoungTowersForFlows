module

public import Flows.Framework.Obstructions.ObstructionLaplaceBase

/-! # The uncentered correlation transform on the right half-plane -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι} (V : T.Realization)
    {χ : ℝ → ℝ} {z : ℂ} {F G : X → ℂ}

/-- Observable with a future phase.
The symbolic past does not enter the test. -/
def observable (χ : ℝ → ℝ) (F : X → ℂ) (w : (X × (ℕ → ι)) × ℝ) :=
  F w.1.1 * (χ w.2 : ℂ)

/-- Uncentered bilinear correlation.
No complex conjugation is applied to the final observable. -/
def uncentered (χ : ℝ → ℝ) (F G : X → ℂ) (t : ℝ) :=
  ∫ w, observable χ F w * observable χ G (V.D.flow.act t w) ∂V.towerMeasure

/-- Absolute convergence in the open right half-plane. -/
theorem integrable_uncentered (h : Cutoff χ T.c) (hF : Measurable F) (hf : ∀ x, ‖F x‖ ≤ 1)
    (hG : Measurable G) (hg : ∀ x, ‖G x‖ ≤ 1) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z*t) * uncentered V χ F G t) (Ici 0) := by
  let _ : IsFiniteMeasure V.towerMeasure := ⟨V.tower_mass.trans_lt ENNReal.one_lt_top⟩
  have hh : Cutoff χ V.D.c := V.lower_eq.symm ▸ h
  exact (flight_swap V.D V.towerMeasure hh (hF.comp measurable_fst) (fun p => hf p.1)
    (hG.comp measurable_fst) (fun p => hg p.1) hz).1

/-- Return expansion of the Laplace transform.
The ordered term comes from trajectories without a completed return.
All positive indices have the same two height factors. -/
theorem laplace_uncentered (h : Cutoff χ T.c) (hF : Measurable F) (hf : ∀ x, ‖F x‖ ≤ 1)
    (hG : Measurable G) (hg : ∀ x, ‖G x‖ ≤ 1) (hz : 0 < z.re) :
    laplace z (uncentered V χ F G) =
      (baseline χ z * (∫ x, F x * G x ∂T.ν) +
        cutoffTransform χ z * cutoffTransform χ (-z) *
          ∑' n : ℕ, ∫ x, F x * Complex.exp (-z * elapsed T.F T.B.timeS (n+1) x) *
            G (T.F^[n+1] x) ∂T.ν) / ↑(∫ x, T.B.timeS x ∂T.ν) := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure V.towerMeasure := ⟨V.tower_mass.trans_lt ENNReal.one_lt_top⟩
  have hh : Cutoff χ V.D.c := V.lower_eq.symm ▸ h
  have hm : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  have hr : Integrable V.D.r V.E.m :=
    (hm.integrable_comp_of_integrable T.integrable).congr V.roof_eq.symm
  have he : (∫ p, (F ∘ Prod.fst) p * (G ∘ Prod.fst) p ∂V.E.m) =
      ∫ x, F x * G x ∂T.ν := by
    conv_rhs => rw [← hm.map_eq,integral_map hm.measurable.aemeasurable
      (show Measurable (fun x => F x * G x) from hF.mul hG).aestronglyMeasurable]
    rfl
  refine (flight_swap V.D V.towerMeasure hh (hF.comp measurable_fst) (fun p => hf p.1)
    (hG.comp measurable_fst) (fun p => hg p.1) hz).2.trans ?_
  rw [integral_lift V,flight_region V.D V.E.m hr hh (hF.comp measurable_fst)
    (fun p => hf p.1) (hG.comp measurable_fst) (fun p => hg p.1) hz,he]
  simp_rw [arrival_integral V hF hG z]
  rfl

end
end Flows.Framework.YoungStructure.Obstruction

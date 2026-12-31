module

public import Flows.Framework.Plaques.UnstableMeasure
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Integration over preceding unstable roof intervals -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)
open scoped ENNReal
noncomputable section
local notation "Z" => (X × (ℕ → ι)) × ℝ
open NaturalExtension

/-- Fiber integral.
Keep the future and past fixed and integrate over unstable height. -/
def fiberIntegral (k : M → ℝ) (p : X × (ℕ → ι)) : ℝ :=
  ∫ s in Ico (-V.previousTime p.2) 0, k (orbit ψ T.u V.π p s)

/-- Integration over height.
Removing the finite positive normalization preserves integrability. -/
theorem integrate_height {k : M → ℝ} (hk : Integrable k V.phaseMeasure) :
    Integrable (V.fiberIntegral k) V.E.m ∧
    (∫ x, k x ∂V.phaseMeasure) =
      (∫ x, T.B.timeS x ∂T.ν)⁻¹ * ∫ p, V.fiberIntegral k p ∂V.E.m := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  obtain ⟨h0,hf,he⟩ := V.E.mean T.timeS T.integrable T.positive T.lower_ae
  rw [he] at h0 hf
  have hp := ENNReal.ofReal_pos.mp (pos_of_ne_zero h0)
  let f := k ∘ uncurry (orbit ψ T.u V.π)
  have hi : Integrable f V.unstableMeasure := V.unstable_projection.integrable_comp_of_integrable hk
  have hj : Integrable (V.previousRegion.indicator f) (V.E.m.prod volume) :=
    (integrable_indicator_iff V.measurable_previousRegion).mpr
      ((integrable_smul_measure (ENNReal.inv_ne_zero.mpr hf)
        (ENNReal.inv_ne_top.mpr h0)).mp hi)
  have heq (p : X × (ℕ → ι)) :
      (∫ s, V.previousRegion.indicator f (p,s)) = V.fiberIntegral k p := by
    unfold fiberIntegral
    rw [← integral_indicator measurableSet_Ico]
    rfl
  constructor
  · simpa only [heq] using hj.integral_prod_left
  rw [← V.unstable_projection.map_eq,integral_map V.unstable_projection.measurable.aemeasurable
    (by rw [V.unstable_projection.map_eq]; exact hk.aestronglyMeasurable),
    unstableMeasure,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hp.le,
    smul_eq_mul,← integral_indicator V.measurable_previousRegion]
  exact congrArg (_ * ·) ((integral_prod _ hj).trans (integral_congr_ae
    (Eventually.of_forall heq)))

end
end Realization
end YoungStructure
end Flows.Framework

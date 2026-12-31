module

public import Flows.Framework.Profiles.CountRate

/-! # Averaging a bound in terms of the completed return count -/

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

include V in
/-- Average bound. On futures below the threshold
use the uniform bound four. On the complement use contraction. -/
theorem count_average (ht : T.ExponentialTail) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ t : ℝ, 0 ≤ t → ∀ f : X → ℝ,
      Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 4) →
      (∀ x, f x ≤ T.C * T.lam ^ T.partialMap.count x t) →
      Integrable f T.ν ∧ (∫ x, f x ∂T.ν) ≤ D * Real.exp (-c*t) := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  let _ := T.countable
  obtain ⟨c,D,hc,hD,h⟩ := V.count_rate ht
  have hC := zero_lt_one.trans_le T.constant
  refine ⟨c,4*D+T.C,hc,by positivity,fun t ht f hm hf hb hg => ?_⟩
  obtain ⟨n,hn,hk⟩ := h t ht
  let S := {x | T.partialMap.count x t < n}
  have hm' : Measurable (fun x => T.partialMap.count x t) :=
    (T.partialMap.measurable_count T.strips.invariant.measurable T.timeS
      (MeasurableSet.iUnion T.strips.sets)).comp (measurable_id.prodMk measurable_const)
  have hs : MeasurableSet S := measurableSet_lt hm' measurable_const
  have hi : Integrable f T.ν := (integrable_const (4:ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hf x)]; exact hb x)
  refine ⟨hi,?_⟩
  have hu : Integrable (S.indicator (fun _ => (4:ℝ))) T.ν := (integrable_const _).indicator hs
  have hv : Integrable (fun _ => T.C * Real.exp (-c*t)) T.ν := integrable_const _
  refine le_trans (integral_mono hi (hu.add hv) ?_) ?_
  · intro x
    simp only [Pi.add_apply]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact (hb x).trans (le_add_of_nonneg_right (by positivity))
    rw [indicator_of_notMem hx,zero_add]
    exact (hg x).trans (mul_le_mul_of_nonneg_left (hk _ (le_of_not_gt hx)) hC.le)
  · simp only [Pi.add_apply]
    rw [integral_add hu hv,integral_indicator_const _ hs,integral_const,
      measureReal_def,measureReal_def,T.mass,ENNReal.toReal_one,smul_eq_mul,one_smul]
    have hh : (T.ν S).toReal ≤ D * Real.exp (-c*t) :=
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mp hn
    linarith

end
end Realization
end YoungStructure
end Flows.Framework

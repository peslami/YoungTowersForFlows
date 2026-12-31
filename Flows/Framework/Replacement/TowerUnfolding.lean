module

public import Flows.Framework.Replacement.IntegerStep

/-! # Unfolding the half-open suspension over all integer origins -/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework.Tower.Suspension
variable {P : Type*} [MeasurableSpace P] (D : Suspension P)
noncomputable section

/-- Unique representative. The next height is
strictly negative precisely when the current height is below the roof. -/
theorem unique_origin (z : P × ℝ) :
    ∃! i : ℤ, D.atOrigin i z ∈ region D.r := by
  have he (i : ℤ) :
      (D.atOrigin (i+1) z).2 = (D.atOrigin i z).2 - D.r (D.atOrigin i z).1 := by
    rw [D.origin_next]; rfl
  have h := crossing (f := fun i => (D.atOrigin i z).2) D.positive
    (fun i => by rw [he]; linarith [D.lower (D.atOrigin i z).1])
  simpa only [he,sub_neg,region,mem_ofPred_eq,mem_Ico] using h

/-- Translated indicators.
For each point on the full height axis only one summand survives. -/
theorem sum_region (k : P × ℝ → ℝ≥0∞) (z : P × ℝ) :
    (∑' i : ℤ, (D.atOrigin (-i) ⁻¹' region D.r).indicator k z) = k z := by
  obtain ⟨i,hi,hu⟩ := D.unique_origin z
  rw [tsum_eq_single (-i)]
  · simp only [neg_neg]
    exact indicator_of_mem (show z ∈ D.atOrigin i ⁻¹' region D.r from hi) k
  exact fun j hj => indicator_of_notMem (fun h => hj (by have := hu (-j) h; omega)) k

variable {m : Measure P} [SFinite m]

/-- Change of origin in one integral.
Move the restriction to the inverse image under the opposite step. -/
theorem origin_integral (hR : MeasurePreserving D.R m m)
    {k : P × ℝ → ℝ≥0∞} (hk : Measurable k) (i : ℤ) :
    (∫⁻ z in region D.r, k (D.atOrigin i z) ∂m.prod volume) =
    ∫⁻ z, (D.atOrigin (-i) ⁻¹' region D.r).indicator k z ∂m.prod volume := by
  have hm := D.measurable_origin (-i) (measurable_region D.measurable)
  rw [← (D.origin_preserves hR i).lintegral_comp (hk.indicator hm),
    ← lintegral_indicator (measurable_region D.measurable)]
  apply lintegral_congr
  intro z
  by_cases h : z ∈ region D.r <;> simp [indicator,h,D.origin_cancel]

/-- For Lemma 7.4. Unfolding. Nonnegative measurable functions
need no summability assumption. The reciprocal mean comes from
normalizing the measure of the half-open tower. -/
theorem unfolding (hR : MeasurePreserving D.R m m)
    {k : P × ℝ → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ z, ∑' i : ℤ, k (D.atOrigin i z) ∂lift m D.r) =
      (∫⁻ p, ENNReal.ofReal (D.r p) ∂m)⁻¹ * ∫⁻ z, k z ∂m.prod volume := by
  rw [lift, lintegral_smul_measure,smul_eq_mul]
  congr 1
  rw [lintegral_tsum (f := fun i z => k (D.atOrigin i z)) (fun i => (hk.comp (D.measurable_origin i)).aemeasurable)]
  simp_rw [D.origin_integral hR hk]
  rw [← lintegral_tsum (fun i => (hk.indicator
    (D.measurable_origin (-i) (measurable_region D.measurable))).aemeasurable)]
  exact lintegral_congr (D.sum_region k)

end
end Flows.Framework.Tower.Suspension

import Flows.Billiards3D.Towers.JoinOccupation

/-! # The occupation integral up to the first positive return -/

open Set MeasureTheory Filter
open scoped ENNReal Classical Topology
noncomputable section
namespace Flows.Billiards3D.Section.Visit

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → X} {E : Set X} {g : X → ℝ≥0∞} {K : ℝ≥0∞}

omit [MeasurableSpace X] in
/-- Only indices strictly below the first return contribute. -/
theorem contribution_sum (g : X → ℝ≥0∞) {x : X} (h : 1 ≤ first f E x) :
    (∑' n : ℕ, contribution f E g n x) =
      ∑ n ∈ Finset.range (first f E x), g (f^[n] x) := by
  have he (n : ℕ) : x ∈ f ⁻¹' avoids f E n ↔ n < first f E x := by
    obtain ⟨hp,hq⟩ := (first_eq h).mp rfl
    constructor
    · intro hn
      by_contra! hh
      apply hn (first f E x - 1) (by omega)
      rw [← Function.iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel h]
      exact hp
    intro hn i hi
    rw [← Function.iterate_succ_apply]
    exact hq _ (by omega) (by omega)
  rw [tsum_eq_sum (s := Finset.range (first f E x))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [contribution,indicator_of_mem ((he n).mpr (Finset.mem_range.mp hn))]
    rfl
  intro n hn
  exact indicator_of_notMem (fun ha => hn (Finset.mem_range.mpr ((he n).mp ha))) _

/-- The contribution at the cutoff tends to zero. -/
theorem last_zero (hf : MeasurePreserving f μ μ) (he : MeasurableSet E)
    (hg : ∀ᵐ x ∂μ, g x ≤ K) (hk : K ≠ ∞)
    (ht : Tendsto (fun n => μ (avoids f E n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, contribution f E g n x ∂μ) atTop (𝓝 0) := by
  have hh := ENNReal.Tendsto.const_mul ht (a := K) (Or.inr hk)
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => zero_le) (fun n => ?_)
  have hm := avoids_meas hf.measurable he n
  rw [contribution,lintegral_indicator (hf.measurable hm)]
  refine le_trans (lintegral_mono_ae (ae_restrict_of_ae
    ((hf.iterate n).quasiMeasurePreserving.ae hg))) ?_
  rw [setLIntegral_const,hf.measure_preimage hm.nullMeasurableSet]

/-- Occupation integral without a normalization factor. -/
theorem occupation [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ) (he : MeasurableSet E)
    (hm : Measurable g) (hg : ∀ᵐ x ∂μ, g x ≤ K) (hk : K ≠ ∞)
    (ht : Tendsto (fun n => μ (avoids f E n)) atTop (𝓝 0)) :
    (∫⁻ x in E, ∑ n ∈ Finset.range (first f E x), g (f^[n] x) ∂μ) =
      ∫⁻ x, g x ∂μ := by
  have ha : (∫⁻ x in E, ∑ n ∈ Finset.range (first f E x), g (f^[n] x) ∂μ) =
      (∫⁻ x in E, ∑' n : ℕ, contribution f E g n x ∂μ) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem he,ae_restrict_of_ae (first_positive hf he)] with x hx hp
    exact (contribution_sum g (hp hx)).symm
  rw [ha,lintegral_tsum (fun n => (contribution_meas hf.measurable he hm n).aemeasurable)]
  let a := fun j => ∫⁻ x in E, contribution f E g j x ∂μ
  have h := (show Summable a from CompleteLattice.summable).hasSum.tendsto_sum_nat.add
    (last_zero hf he hg hk ht)
  rw [add_zero] at h
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr
    (fun n => (partial_occupation hf he hm n).symm))

end Flows.Billiards3D.Section.Visit

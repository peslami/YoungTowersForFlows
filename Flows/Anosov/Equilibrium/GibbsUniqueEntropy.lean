module

public import Flows.Anosov.Equilibrium.GibbsEntropy

/-! # Comparison with a weighted family of disjoint sets -/

@[expose] public section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Cells
variable {M I J : Type} [MeasurableSpace M] [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSingletonClass I] [MeasurableSingletonClass J] [Fintype I] [Fintype J]
    {μ : Measure M} [IsFiniteMeasure μ] {f : M → I} {g : M → J} {Z : M → ℝ}

/-- An entropy bound from finite weights.
The weights need only dominate the exponential on a full set.
No positivity is required on unused labels. -/
theorem weighted (hμ : μ univ = 1) (hf : Measurable f) (hZ : Integrable Z μ)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (hb : ∀ᵐ x ∂μ, exp (Z x) ≤ w (f x)) :
    H μ f + (∫ x, Z x ∂μ) ≤ 0 := by
  let k := fun i => w i / mass μ f i - 1
  have he (i) : mass μ f i * k i ≤ w i - mass μ f i := by
    by_cases h : mass μ f i = 0
    · simpa [h] using hw i
    unfold k
    rw [mul_sub,mul_one,mul_div_cancel₀ _ h]
  rw [formula hf,← integral_add (finite μ hf (fun i => -log (mass μ f i))) hZ]
  refine le_trans (b := ∫ x, k (f x) ∂μ) ?_ ?_
  · refine integral_mono_ae ((finite μ hf (fun i => -log (mass μ f i))).add hZ)
      (finite μ hf k) ?_
    filter_upwards [positive hf,hb] with x hx hu
    have h := log_le_sub_one_of_pos (div_pos (exp_pos (Z x)) hx)
    rw [log_div (exp_pos _).ne' hx.ne',log_exp,sub_eq_neg_add] at h
    exact h.trans (sub_le_sub (div_le_div_of_nonneg_right hu hx.le) le_rfl)
  rw [integral hf k]
  refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
  rw [Finset.sum_sub_distrib,total hf,measureReal_def,hμ,ENNReal.toReal_one]
  exact sub_nonpos.mpr hs

/-- An additional finite label.
For each fixed value of the additional label the comparison weights
sum to at most one. The entropy of that label bounds the cost of
reusing the same mass for other values. -/
theorem weighted_pair (hμ : μ univ = 1) (hf : Measurable f) (hg : Measurable g)
    (hZ : Integrable Z μ) {w : J → I → ℝ}
    (hw : ∀ j i, 0 ≤ w j i) (hs : ∀ j, ∑ i, w j i ≤ 1)
    (hb : ∀ x, exp (Z x) ≤ w (g x) (f x)) :
    H μ f + (∫ x, Z x ∂μ) ≤ H μ g := by
  let W := fun i : J × I => mass μ g i.1 * w i.1 i.2
  have hs' : ∑ i, W i ≤ 1 := by
    rw [Fintype.sum_prod_type]
    refine le_trans (b := ∑ j, mass μ g j) (Finset.sum_le_sum ?_) ?_
    · intro j _
      simp only [W]
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right measureReal_nonneg (hs j)
    rw [total hg,measureReal_def,hμ,ENNReal.toReal_one]
  let k := fun j => -log (mass μ g j)
  have h := weighted hμ (hg.prodMk hf) (hZ.sub (finite μ hg k))
    (w := W) (fun _ => mul_nonneg measureReal_nonneg (hw _ _)) hs'
  have hu : ∀ᵐ x ∂μ, exp (Z x - k (g x)) ≤ W (g x,f x) := by
    filter_upwards [positive hg] with x hx
    unfold k W
    rw [sub_neg_eq_add,exp_add,exp_log hx,mul_comm]
    exact mul_le_mul_of_nonneg_left (hb x) hx.le
  specialize h hu
  simp only [Pi.sub_apply] at h
  rw [integral_sub hZ (finite μ hg k)] at h
  have hm := mono (μ := μ) hf (hg.prodMk hf) (fun _ _ he => congrArg Prod.snd he)
  rw [formula hg]
  unfold k at h
  linarith only [hm,h]

end Flows.Anosov.Cells

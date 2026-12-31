module

public import Flows.Anosov.Orientation.OrientationCells

/-! # Entropy of a common refinement -/

@[expose] public section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Cells
variable {M I J : Type} [MeasurableSpace M] [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSingletonClass I] [MeasurableSingletonClass J] [Fintype I] [Fintype J]
    {μ : Measure M} [IsFiniteMeasure μ] {f : M → I} {g : M → J}

/-- Logarithmic comparison.
Bound the contribution of one intersection by the two marginal cell terms and an error. -/
theorem compare {x y z : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hz : x ≤ z) :
    -x * log x ≤ x * (-log y + -log z) + (y*z - x) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simpa using mul_nonneg hy hz
  have h₁ := h.trans_le hy
  have h₂ := h.trans_le hz
  have h₃ := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (div_pos (mul_pos h₁ h₂) h)) h.le
  rw [log_div (mul_pos h₁ h₂).ne' h.ne',log_mul h₁.ne' h₂.ne',sub_mul,sub_mul,
    div_mul_cancel₀ _ h.ne'] at h₃
  linarith

/-- Subadditivity for two partitions.
Sum the cell estimates and cancel the error using total mass one. -/
theorem pair (hμ : μ univ = 1) (hf : Measurable f) (hg : Measurable g) :
    H μ (fun x => (f x,g x)) ≤ H μ f + H μ g := by
  let l := fun x => (f x,g x)
  let k := fun i : I × J => -log (mass μ f i.1) + -log (mass μ g i.2)
  have hl : Measurable l := hf.prodMk hg
  have ht : μ.real univ = 1 := by simp [measureReal_def,hμ]
  have he : H μ f + H μ g = ∑ i, mass μ l i * k i := by
    rw [formula hf,formula hg,← integral_add (finite μ hf (fun i => -log (mass μ f i)))
      (finite μ hg (fun i => -log (mass μ g i))),← integral hl k]
  have hsum : (∑ i : I × J, mass μ f i.1 * mass μ g i.2) = ∑ i, mass μ l i := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,total hf,total hg,total hl,ht,mul_one]
  rw [he]
  calc
    _ ≤ ∑ i, (mass μ l i * k i + (mass μ f i.1 * mass μ g i.2 - mass μ l i)) := by
      refine Finset.sum_le_sum fun i _ => compare measureReal_nonneg ?_ ?_
      · exact measureReal_mono fun x hx => congrArg Prod.fst (show l x = i from hx)
      exact measureReal_mono fun x hx => congrArg Prod.snd (show l x = i from hx)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hsum,sub_self,add_zero]

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
/-- Nonnegativity.
Every cell has mass at most one. -/
theorem nonneg (hμ : μ univ = 1) (f : M → I) : 0 ≤ H μ f := by
  refine Finset.sum_nonneg fun i _ => ?_
  have hm : mass μ f i ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq
    (by simp [measureReal_def,hμ])
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr measureReal_nonneg)
    (log_nonpos measureReal_nonneg hm)

end Flows.Anosov.Cells

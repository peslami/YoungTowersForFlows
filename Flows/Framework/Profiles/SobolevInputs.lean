module

public import Flows.Framework.Profiles.SobolevTranslation
public import Flows.Framework.Plaques.ScaleInterpolation

/-! # The Sobolev estimate for the dyadic inputs -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {r Q : ℝ} {f : ℝ → ℝ}
variable {K : ℝ}

/-- Norm bound for an arbitrary representative.
The integral of the square depends only on the L² class. -/
theorem height_of_memLp (hf : MemLp f 2 volume) :
    HeightBound f ‖hf.toLp f‖ := by
  refine ⟨norm_nonneg _,hf.integrable_sq,?_⟩
  rw [← height_norm_sq]
  exact (integral_congr_ae (hf.coeFn_toLp.symm.mono fun s he => congrArg (· ^ 2) he)).le

/-- Uniform L² estimate.
Pass to a measurable representative before applying the quarter
difference bound. Both evaluations respect almost-everywhere equality. -/
theorem input_height (hf : MemLp f 2 volume) (Q : ℝ) (i : ℕ) :
    HeightBound (heightInput Q i f) ‖hf.toLp f‖ := by
  by_cases hi : i = 0
  · simpa only [heightInput,hi,ite_true] using height_of_memLp hf
  let u := hf.toLp f
  have hu : HeightBound u ‖u‖ :=
    ⟨norm_nonneg _,(Lp.memLp u).integrable_sq,(height_norm_sq u).le⟩
  apply (hu.quarter (Lp.stronglyMeasurable u).measurable (dyadicWidth Q i)).translated (a := 0)
  filter_upwards [hf.coeFn_toLp,(measurePreserving_add_right volume (dyadicWidth Q i)).quasiMeasurePreserving.ae_eq_comp
    hf.coeFn_toLp] with s hs ht
  change u (s+dyadicWidth Q i) = f (s+dyadicWidth Q i) at ht
  change u s = f s at hs
  simp only [heightInput,ite_eq_right hi,sub_zero,hs,ht]

namespace SobolevLine
variable (h : SobolevLine f)

/-- H¹ norm.
Combine the squared L² norms of the function and derivative. -/
def normH1 := Real.sqrt (‖h.finite.toLp f‖^2 + ‖h.gradient.toLp (deriv h.value)‖^2)

/-- Component bounds.
Both component norms are bounded by the full norm. -/
theorem components :
    ‖h.finite.toLp f‖ ≤ h.normH1 ∧ ‖h.gradient.toLp (deriv h.value)‖ ≤ h.normH1 := by
  unfold normH1
  exact ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)),
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))⟩

/-- Lemma 5.2 (Input estimate). At index zero the input is the
identity. At positive indices use the derivative estimate and the
upper bound on the width. The common constant can be taken to be one. -/
theorem input_bound (hq : 0 ≤ Q) (i : ℕ) :
    HeightBound (heightInput Q i f)
      (min ‖h.finite.toLp f‖ ((2:ℝ)⁻¹ ^ i * h.normH1)) := by
  obtain ⟨ha,hb⟩ := h.components
  have hu := input_height h.finite Q i
  have hv : HeightBound (heightInput Q i f) ((2:ℝ)⁻¹ ^ i * h.normH1) := by
    by_cases hi : i = 0
    · apply hu.mono
      simpa only [hi,pow_zero,one_mul] using ha
    obtain ⟨hr,hl,_⟩ := width_bounds hq i
    have hd := h.translation hr (height_of_memLp h.gradient)
    rw [heightInput,ite_eq_right hi]
    apply hd.scale
    refine (mul_le_of_le_one_left hd.1 (by norm_num)).trans ?_
    exact mul_le_mul hl hb (norm_nonneg _) (by positivity)
  rcases le_total ‖h.finite.toLp f‖ ((2:ℝ)⁻¹ ^ i * h.normH1) with h₁ | h₂
  · rwa [min_eq_left h₁]
  rwa [min_eq_right h₂]

end SobolevLine

end
end Flows.Framework

module

public import Flows.Framework.Profiles.DyadicSplitting
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Squared norm estimates for the triangular average -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {r Q : ℝ} {f : ℝ → ℝ}

/-- Square of an average.
Integrate the supporting affine function of the square at the mean.
The assertion also holds when the first integral is undefined. -/
theorem tent_square (hr : 0 < r) (f : ℝ → ℝ)
    (hi : Integrable (fun v => tent r v * f v ^ 2)) :
    (∫ v, tent r v * f v)^2 ≤ ∫ v, tent r v * f v ^ 2 := by
  by_cases hf : Integrable (fun v => tent r v * f v)
  · let a := ∫ v, tent r v * f v
    have h := integral_mono ((hf.const_mul (2*a)).sub ((tent_integrable r).mul_const (a^2)))
      hi (fun v => by
        simp only [Pi.sub_apply]
        nlinarith [mul_nonneg (tent_nonneg r v) (sq_nonneg (f v-a))])
    simp only [Pi.sub_apply] at h
    rw [integral_sub (hf.const_mul _) ((tent_integrable r).mul_const _),integral_const_mul,
      integral_mul_const,tent_area hr] at h
    unfold a at h
    linarith
  rw [integral_undef hf,zero_pow (by decide : 2 ≠ 0)]
  exact integral_nonneg fun v => mul_nonneg (tent_nonneg _ _) (sq_nonneg _)

/-- Integrated square majorant.
At a fixed translation integrate in height. Outside the kernel
support the whole integrand vanishes. -/
theorem tent_majorant {F : ℝ → ℝ → ℝ} {K : ℝ} (hr : 0 < r)
    (hm : Measurable (uncurry F)) (hb : ∀ v, |v| < r → HeightBound (fun s => F s v) K) :
    let G := fun p : ℝ × ℝ => tent r p.2 * F p.1 p.2 ^ 2
    Integrable G (volume.prod volume) ∧ (∫ p, G p ∂volume.prod volume) ≤ K^2 := by
  intro G
  have hg : Measurable G :=
    ((continuous_tent r).measurable.comp measurable_snd).mul (hm.pow_const _)
  have hi (v : ℝ) : Integrable (fun s => G (s,v)) := by
    by_cases hv : |v| < r
    · exact (hb v hv).2.1.const_mul (tent r v)
    simp [G,tent_zero (le_of_not_gt hv)]
  have he (v : ℝ) : (∫ s, G (s,v)) ≤ tent r v * K^2 := by
    by_cases hv : |v| < r
    · simp only [G,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hb v hv).2.2 (tent_nonneg _ _)
    simp [G,tent_zero (le_of_not_gt hv)]
  have hw := (tent_integrable r).mul_const (K^2)
  have hp (p : ℝ × ℝ) : 0 ≤ G p := mul_nonneg (tent_nonneg _ _) (sq_nonneg _)
  have hj : Integrable G (volume.prod volume) := by
    apply (integrable_prod_iff' hg.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall hi,hw.mono'
      hg.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_⟩
    refine Eventually.of_forall fun v => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [Real.norm_of_nonneg (hp _)] using he v
  refine ⟨hj,?_⟩
  rw [integral_prod_symm G hj]
  exact (integral_mono hj.integral_prod_right hw he).trans_eq (by
    rw [integral_mul_const,tent_area hr,one_mul])

end
end Flows.Framework

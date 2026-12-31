module

public import Flows.Framework.Plaques.FixedLayer

/-! # Removing a height kernel on short flights -/

@[expose] public section
open MeasureTheory Set Filter Function Real
open scoped ENNReal
noncomputable section
namespace Flows.Framework
open Thickening
variable {X Y M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
    {μ : Measure M} {A B L K ξ γ α δ t c : ℝ} {g k : M → ℝ}
namespace Thickening.Kernel
variable [BorelSpace M] {w : ℝ → ℝ} (hw : Kernel w δ ξ K)

/-- Integrable observation at fixed phase. The normalized
kernel times the uniform bound dominates the integrand. -/
theorem integrable_test (hw : Kernel w δ ξ K) (hg : HolderControl g 1 L) (t : ℝ)
    (p : M) : Integrable (fun s => w s * g (ψ.act (t+s) p)) := by
  have hm : Measurable (fun s => w s * g (ψ.act (t+s) p)) :=
    hw.measurable.mul ((hg.continuous one_pos).measurable.comp
      (ψ.measurable.comp ((measurable_const.add measurable_id).prodMk measurable_const)))
  refine (hw.integral.mul_const L).mono' hm.aestronglyMeasurable (Eventually.of_forall ?_)
  intro s
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw.nonneg s)]
  exact mul_le_mul_of_nonneg_left (hg.bound _) (hw.nonneg s)

/-- Measurability and size of the average. Phase regularity
suffices even when the test jumps at a collision. -/
theorem test_average (hw : Kernel w δ ξ K) (hg : HolderControl g 1 L) (t : ℝ) :
    Measurable (average ψ w g t) ∧ ∀ p, |average ψ w g t p| ≤ L := by
  have hm : Measurable fun p : M × ℝ => w p.2 * g (ψ.act (t+p.2) p.1) :=
    (hw.measurable.comp measurable_snd).mul ((hg.continuous one_pos).measurable.comp
      (ψ.measurable.comp ((measurable_const.add measurable_snd).prodMk measurable_fst)))
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,fun p => ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hw.integral.mul_const L)
    (Eventually.of_forall ?_)).trans_eq ?_
  · intro s
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hw.nonneg s)]
    exact mul_le_mul_of_nonneg_left (hg.bound _) (hw.nonneg s)
  · rw [integral_mul_const,hw.mass,one_mul]

/-- Pointwise comparison. Charge the full error at
collisions to the time average of the cutoff. -/
theorem flight (hw : Kernel w δ ξ K) (hd : 0 < δ) (hB : 0 < B)
    (hg : HolderControl g 1 L) (hk : ∀ p, 0 ≤ k p)
    (h : ∀ p, (∀ s : ℝ, |s| ≤ δ → k (ψ.act s p) = 1) ∨
      (∀ s : ℝ, |s| ≤ δ → dist (ψ.act s p) p ≤ B*δ)) (t : ℝ) (p : M) :
    |g (ψ.act t p) - average ψ w g t p| ≤
      L * (B*δ + 2 * average ψ w k t p) := by
  have hl := hg.nonneg
  rcases h (ψ.act t p) with he | he
  · have hh : average ψ w k t p = 1 := by
      refine Eq.trans ?_ hw.mass
      apply integral_congr_ae
      refine Eventually.of_forall fun s => ?_
      rcases le_or_gt |s| δ with hs|hs
      · simp only [add_comm t,ψ.add,he s hs,mul_one]
      · simp [hw.support s hs]
    rw [hh]
    have h₁ := hg.bound (ψ.act t p)
    rw [Real.norm_eq_abs] at h₁
    refine (abs_sub _ _).trans ?_
    nlinarith only [h₁,(hw.test_average (ψ := ψ) hg t).2 p, mul_nonneg hl (mul_pos hB hd).le]
  have hh : 0 ≤ average ψ w k t p :=
    integral_nonneg fun s => mul_nonneg (hw.nonneg _) (hk _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (show 0 ≤ 2 * average ψ w k t p by positivity)) hl)
  have h₁ : g (ψ.act t p) = ∫ s, w s * g (ψ.act t p) := by
    rw [integral_mul_const,hw.mass,one_mul]
  rw [h₁,average,← integral_sub (hw.integral.mul_const _) (hw.integrable_test hg _ _),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hw.integral.mul_const (L*(B*δ)))
    (Eventually.of_forall ?_)).trans_eq ?_
  · intro s
    rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hw.nonneg s)]
    rcases le_or_gt |s| δ with hs|hs
    · rw [add_comm t,ψ.add,norm_sub_rev]
      apply mul_le_mul_of_nonneg_left _ (hw.nonneg s)
      refine (hg.variation _ _).trans ?_
      rw [Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (he s hs) hl
    · simp [hw.support s hs]
  · rw [integral_mul_const,hw.mass,one_mul]

end Thickening.Kernel
end Flows.Framework

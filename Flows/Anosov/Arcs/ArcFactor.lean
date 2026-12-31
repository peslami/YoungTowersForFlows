module

public import Flows.Anosov.Sections.SectionEquilibriumReduction

/-! # Normalized height and transverse factors -/

@[expose] public section
open Flows.Framework
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Arcs

/-- A normalized Lipschitz factor.
The uniform bound and Lipschitz bound use the same constant. -/
structure Factor (μ : Measure ℝ) (f : ℝ → ℝ) (K : ℝ) : Prop where
  continuous : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  size : ∀ x, f x ≤ K
  lip : ∀ x y, |f x - f y| ≤ K * dist x y
  integrable : Integrable f μ
  mass : (∫ x, f x ∂μ) = 1

/-- A cutoff on a prescribed ball.
The normalizing integral has a lower bound in terms of the
mass on the concentric ball of half the radius. -/
theorem normalized_factor (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    {z r m : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hm : 0 < m)
    (h : m ≤ μ.real (closedBall z (r/2))) :
    ∃ f : ℝ → ℝ, Factor μ f (2/(r*m)) ∧ Function.support f ⊆ ball z r := by
  let g := fun x : ℝ => max (r - dist x z) 0
  have hc : Continuous g := by unfold g; fun_prop
  have hs : Function.support g ⊆ ball z r := by
    intro x hx
    have hh : g x ≠ 0 := hx
    by_contra he
    exact hh (max_eq_right (sub_nonpos.mpr (not_lt.mp he)))
  have hg : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z r)
      (hs.trans ball_subset_closedBall)
  have hi := hc.integrable_of_hasCompactSupport hg (μ := μ)
  have hn (x) : 0 ≤ g x := le_max_right _ _
  let a := ∫ x, g x ∂μ
  have ha : r/2*m ≤ a := by
    calc
      _ ≤ r/2 * μ.real (closedBall z (r/2)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = ∫ _ in closedBall z (r/2), r/2 ∂μ := by rw [setIntegral_const,smul_eq_mul,mul_comm]
      _ ≤ ∫ x in closedBall z (r/2), g x ∂μ := by
        refine setIntegral_mono_on (integrableOn_const (measure_closedBall_lt_top.ne))
          hi.integrableOn measurableSet_closedBall ?_
        intro x hx
        exact le_max_of_le_left (by linarith only [mem_closedBall.mp hx])
      _ ≤ a := integral_mono_measure Measure.restrict_le_self (ae_of_all _ hn) hi
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb : 1/a ≤ 2/(r*m) := by
    rw [div_le_div_iff₀ hp (by positivity)]
    linarith
  refine ⟨fun x => g x/a,⟨hc.div_const _,fun x => div_nonneg (hn x) hp.le,?_,?_,
    hi.div_const _,?_⟩,?_⟩
  · intro x
    exact (div_le_div_of_nonneg_right
      (max_le (sub_le_self r dist_nonneg |>.trans hr') zero_le_one) hp.le).trans hb
  · intro x y
    rw [← sub_div,abs_div,abs_of_pos hp]
    have hh : |g x - g y| ≤ dist x y := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
      exact abs_dist_sub_le _ _ _
    exact (div_le_div_of_nonneg_right hh hp.le).trans
      (by rw [← one_mul (dist x y),← div_mul_eq_mul_div]; simpa using
        mul_le_mul_of_nonneg_right hb (dist_nonneg (x := x) (y := y)))
  · rw [integral_div]
    exact div_self hp.ne'
  intro x hx
  exact hs (show g x ≠ 0 from fun he => hx (by simp [he]))

/-- Height cutoff at scale δ. -/
theorem height_factor {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) :
    ∃ f : ℝ → ℝ, Factor volume f (2/(δ^2)) ∧ Function.support f ⊆ ball 0 δ := by
  rw [sq]
  apply normalized_factor volume hd hu hd
  rw [Real.volume_real_closedBall (by positivity)]
  linarith

end Flows.Anosov.Arcs

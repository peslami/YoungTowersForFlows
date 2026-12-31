module

public import Flows.Framework.Replacement.DelayDepths

/-! # Regularity of the delayed sum at a fixed past -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Topology
open NaturalExtension
variable {v : X → ℝ → ℝ} {g : M → ℝ} {L : ℝ}
variable {B γ D : ℝ}

omit [MeasurableSpace X] in
/-- Height variation of the input.
The derivative bound applies on the entire line. -/
theorem input_height (hv : PointwiseRegular v γ B) (x : X) (s t : ℝ) :
    |v x s - v x t| ≤ B * |s-t| := by
  simp only [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun a _ => hv.1 x a)
    (fun a _ => by rw [Real.norm_eq_abs]; exact hv.2.2.1 x a)
    convex_univ (mem_univ _) (mem_univ _)

/-- Variation of one summand.
First change height, including the elapsed time, and then
change the future at the earlier return. -/
theorem delayed_term (hv : PointwiseRegular v γ B) (hb : 0 ≤ B)
    (hg : 0 < γ) (hz : γ ≤ T.ζ) (n : ℕ) (x z : X) (y : ℕ → ι) (s t D : ℝ) :
    |v ((backward T.B)^[n] (x,y)).1 (s-D + preceding (T := T) n (x,y)) -
      v ((backward T.B)^[n] (z,y)).1 (t-D + preceding (T := T) n (z,y))| ≤
      B * (|s-t| + (2*T.C+1) * dist x z ^ γ) := by
  let a := s-D + preceding (T := T) n (x,y)
  let d := t-D + preceding (T := T) n (z,y)
  let u := ((backward T.B)^[n] (x,y)).1
  have ha : |a-d| ≤ |s-t| + 2*T.C * dist x z ^ γ := by
    unfold a d
    rw [add_sub_add_comm,sub_sub_sub_cancel_right]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (preceding_holder hg hz n x z y))
  refine (abs_sub_le _ (v u d) _).trans ?_
  have h₁ := (input_height hv u a d).trans (mul_le_mul_of_nonneg_left ha hb)
  have h₂ := (hv.2.2.2 u ((backward T.B)^[n] (z,y)).1 d).trans
    (mul_le_mul_of_nonneg_left (backward_holder hg n x z y) hb)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Uniform estimates for the delayed sum.
Choose the count from the support radius alone. At a fixed
past the same list handles both terms of each difference. -/
theorem delayed_regular (T : YoungStructure ψ X Y ι) (L : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (v : X → ℝ → ℝ) (γ B : ℝ),
      (∀ x t, v x t ≠ 0 → |t| ≤ L) → PointwiseRegular v γ B →
      0 ≤ B → 0 < γ → γ ≤ T.ζ → ∀ D : ℝ,
      (∀ p s, |delayedSum T v D p s| ≤ N * B) ∧
      ∀ x z y s t, |s-t| ≤ 1 →
        |delayedSum T v D (x,y) s - delayedSum T v D (z,y) t| ≤
          N * (B * (|s-t| + (2*T.C+1) * dist x z ^ γ)) := by
  obtain ⟨N,hN,h⟩ := delay_depths T L
  refine ⟨N,hN,fun v γ B hs hv hb hg hz D => ⟨?_,?_⟩⟩
  · rintro ⟨x,y⟩ s
    obtain ⟨A,hA,ha⟩ := h D s y
    rw [ha v hs x s (by simp),← Real.norm_eq_abs]
    refine (norm_sum_le_of_le A (n := fun _ => B) (fun n _ =>
      (Real.norm_eq_abs _).le.trans (hv.2.1 _ _))).trans ?_
    rw [Finset.sum_const,hA,nsmul_eq_mul]
  intro x z y s t ht
  obtain ⟨A,hA,ha⟩ := h D s y
  rw [ha v hs x s (by simp),ha v hs z t ht,← Finset.sum_sub_distrib,← Real.norm_eq_abs]
  refine (norm_sum_le_of_le A (n := fun _ => B * (|s-t| + (2*T.C+1) * dist x z ^ γ))
    (fun n _ => (Real.norm_eq_abs _).le.trans (delayed_term hv hb hg hz (n+1) x z y s t D))).trans ?_
  rw [Finset.sum_const,hA,nsmul_eq_mul]

end
end Flows.Framework.YoungStructure.Realization

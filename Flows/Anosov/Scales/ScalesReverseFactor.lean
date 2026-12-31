module

public import Flows.Anosov.Scales.ScalesCenteredBall

/-! # Expansion under reversal -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n m : ℕ} {l l' x y C : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

/-- Reversed unstable factor.
Identify the stable factor at the opposite time. -/
theorem un_reverse (A : Flow M) (t : ℝ) (p : M) :
    A.backward.un t p = A.st (-t) p :=
  A.multiplier_unique A.stable_line (t := -t) (x := p)
    (A.backward.factor_spec A.backward.unstable_line t p) (A.factor_spec A.stable_line (-t) p)

/-- Bound on stable expansion.
Allow negative times in a bounded range. -/
theorem stable_bounded (A : Flow M) (H : ℝ) :
    ∃ K > 0, ∀ t : ℝ, -H ≤ t → ∀ p, A.st t p ≤ K := by
  let := A.compact
  let := A.connected
  obtain ⟨D,a,hD,ha,h⟩ := A.hyperbolic
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (A.factor_continuous A.stable_line (-H)).continuousOn
  refine ⟨A.st (-H) p*D,mul_pos (A.factor_pos A.stable_line _ _) hD,?_⟩
  intro t ht q
  have hs : 0 ≤ H+t := by linarith
  have he : exp (-a*(H+t)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hs)
  have hh : A.st (H+t) q ≤ D := (A.factor_upper A.stable_line _ _ _
    (h _ hs q).1).trans (mul_le_of_le_one_right hD.le he)
  conv_lhs => rw [show t = -H+(H+t) by ring,st,
    A.factor_add A.stable_line (fun t y v => (A.invariant t y v).1.mp)]
  exact mul_le_mul (hp (mem_univ _)) hh (A.factor_pos A.stable_line _ _).le
    (A.factor_pos A.stable_line _ _).le

/-- Cancellation.
Pair forward contraction with the reversed expansion at a shifted terminal point. -/
theorem stable_cancel (A : Flow M) (H : ℝ) :
    ∃ K > 0, ∀ t : ℝ, ∀ p : M, ∀ τ : ℝ, |τ| ≤ H →
      A.backward.un t (A.act τ (A.act t p)) * A.st t p ≤ K := by
  obtain ⟨C,hC,h⟩ := stable_bounded A H
  refine ⟨C*C,mul_pos hC hC,?_⟩
  intro t p τ hτ
  have he (s r : ℝ) (q : M) : A.st (s+r) q = A.st s (A.act r q) * A.st r q :=
    A.factor_add A.stable_line (fun s x v => (A.invariant s x v).1.mp) s r q
  have hf := A.factor_reciprocal A.stable_line (fun s x v => (A.invariant s x v).1.mp) τ
    (A.act t p)
  change A.st (-τ) _ * A.st τ _ = 1 at hf
  rw [un_reverse]
  calc
    _ = A.st (-t) (A.act τ (A.act t p)) *
        (A.st (-τ) (A.act τ (A.act t p)) * A.st τ (A.act t p)) * A.st t p := by
      rw [hf,mul_one]
    _ = A.st (-τ) (A.act τ (A.act t p)) * A.st τ p := by
      rw [show A.st τ p = A.st ((-t+τ)+t) p by rw [show -t+τ+t = τ by ring],he,he]
      ring
    _ ≤ C*C := mul_le_mul (h _ (neg_le_neg (abs_le.mp hτ).2) _) (h _ (abs_le.mp hτ).1 _)
      (A.factor_pos A.stable_line _ _).le hC.le

end Flows.Anosov.Scales

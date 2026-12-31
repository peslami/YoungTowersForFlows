module

public import Flows.Anosov.Scales.ScalesReverseFactor

/-! # Joining unstable expansions -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U W : Box A} {T r x y : ℝ} {p : ℝ × ℝ}

/-- Bound on unstable expansion.
Use the stable bound for the reversed flow. -/
theorem unstable_bounded (A : Flow M) (H : ℝ) :
    ∃ K > 0, ∀ t : ℝ, t ≤ H → ∀ p, A.un t p ≤ K := by
  obtain ⟨K,hK,h⟩ := stable_bounded A.backward H
  refine ⟨K,hK,?_⟩
  intro t ht p
  have he (s : ℝ) : A.backward.st s p = A.un (-s) p :=
    A.multiplier_unique A.unstable_line (t := -s) (x := p)
      (A.backward.factor_spec A.backward.stable_line s p)
      (A.factor_spec A.unstable_line (-s) p)
  simpa only [he,neg_neg] using h (-t) (neg_le_neg ht) p

/-- Composition with a bounded phase.
Compare the product to expansion over the entire passage. -/
theorem unstable_join (A : Flow M) (H : ℝ) :
    ∃ K > 0, ∀ m n : ℝ, ∀ p : M, ∀ τ : ℝ, |τ| ≤ H →
      A.un n (A.act τ (A.act m p)) * A.un m p ≤ K * A.un (m+n) p := by
  obtain ⟨C,hC,h⟩ := unstable_bounded A H
  refine ⟨C*C,mul_pos hC hC,?_⟩
  intro m n p τ hτ
  have he (s r : ℝ) (q : M) : A.un (s+r) q = A.un s (A.act r q) * A.un r q :=
    A.factor_add A.unstable_line (fun s x v => (A.invariant s x v).2.mp) s r q
  have hf := A.factor_reciprocal A.unstable_line
    (fun s x v => (A.invariant s x v).2.mp) τ (A.act m p)
  change A.un (-τ) _ * A.un τ _ = 1 at hf
  have hp (s : ℝ) (q : M) : 0 < A.un s q := A.factor_pos A.unstable_line s q
  calc
    _ = A.un n (A.act τ (A.act m p)) *
        (A.un (-τ) (A.act τ (A.act m p)) * A.un τ (A.act m p)) * A.un m p := by
      rw [hf,mul_one]
    _ = A.un (-τ) (A.act τ (A.act m p)) * A.un (τ+(m+n)) p := by
      rw [show τ+(m+n) = n+τ+m by ring,he,he]
      ring
    _ = (A.un (-τ) (A.act τ (A.act m p)) * A.un τ (A.act (m+n) p)) * A.un (m+n) p := by
      rw [he τ, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (h _ (neg_le.mpr (abs_le.mp hτ).1) _)
        (h _ (abs_le.mp hτ).2 _) (hp _ _).le hC.le) (hp _ _).le

end Flows.Anosov.Scales

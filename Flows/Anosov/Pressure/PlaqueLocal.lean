module

public import Flows.Anosov.Pressure.PlaqueJoin

/-! # Lower mass input from uniform local separated sums -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

/-- Local comparison with a fixed transition.
Every short interval carries a fixed fraction of the global partition sum
after a common additional time. The separation is unchanged. -/
def LocalSums (C : Set (LeafDistance A ℝ a)) (φ : M → ℝ) (r t c : ℝ) :=
  ∀ D ∈ C, ∀ p : ℝ, ∀ n : ℕ, 0 < n → ∃ F : Finset ℝ,
    (∀ x ∈ F, dist p x ≤ r/8) ∧ D.SeparatedAt (n+t) (r/2) F ∧
    c * partitionSum C φ r n ≤ ∑ x ∈ F, D.weight φ 0 (n+t) x

/-- Uniform lower bound after normalization.
Only the fixed transition and the single distortion error survive
the normalization by the growth rate. -/
theorem LocalSums.lower (h : LocalSums C φ r t c) (hpos : 0 < c)
    (ht : 0 ≤ t) {b : ℝ}
    (hl : ∀ n : ℕ, 0 < n → exp (n*P - b) ≤ partitionSum C φ r n) :
    PackingLower C φ P (r/8) (r/2) (c * exp (-t*P-b)) := by
  intro D hD p T
  obtain ⟨n,hn⟩ := exists_nat_gt (max T 0)
  have hn' : 0 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_right T 0) hn)
  obtain ⟨F,hF,hs,hb⟩ := h D hD p n hn'
  refine ⟨n+t,by linarith [le_max_left T 0],F,hF,hs,?_⟩
  calc
    _ = exp (-(n+t)*P) * (c * exp (n*P-b)) := by
      rw [mul_left_comm,← exp_add]
      ring_nf
    _ ≤ exp (-(n+t)*P) * ∑ x ∈ F, D.weight φ 0 (n+t) x :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hl n hn') hpos.le).trans hb)
        (exp_pos _).le
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      unfold weight logCost
      rw [← exp_add]
      ring_nf


end Flows.Anosov.Flow.LeafDistance

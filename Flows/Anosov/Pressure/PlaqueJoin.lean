module

public import Flows.Anosov.Pressure.PlaqueReal

/-! # Packing estimates from concatenation with a fixed transition -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

open scoped Topology

/-- Uniform upper estimate from a fixed transition.
The duration of the transition can be real. Splitting it off costs one
fixed partition sum, independent of both integer block lengths. -/
theorem packing_of_join (hn : C.Nonempty) (hu : ∀ D ∈ C, D.UnitLine) (hc : Translated C)
    (ha : 0 < a) (hf : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hl : Tendsto (fun n : ℕ => log (partitionSum C φ r n) / n) atTop (𝓝 P))
    (ht : 0 ≤ t) (hB : 0 < B)
    (hj : ∀ n m : ℕ, 0 < n → 0 < m → partitionSum C φ r n * partitionSum C φ r m ≤
      B * partitionSum C φ r (n+m+t)) :
    ∃ H > 0, PackingUpper C φ P r (r/2) H := by
  let J := B * (exp (K / (a*α) * r^α) * partitionSum C φ r t)
  have hJ : 0 < J := mul_pos hB (mul_pos (exp_pos _)
    (partition_pos hn hu ha (hf.continuous hα) hr ht))
  refine ⟨_,mul_pos (exp_pos _) hJ,packing_real hu ha hf hα hr ?_⟩
  have hz (n : ℕ) := partition_pos hn hu ha (hf.continuous hα) hr (Nat.cast_nonneg n)
  intro n h
  refine repeated_blocks hz hl hJ ?_ h
  intro k m hk hm
  refine (hj k m hk hm).trans ?_
  unfold J
  rw [Nat.cast_add,mul_assoc B]
  exact mul_le_mul_of_nonneg_left (partition_add hn hu hc ha hf hα hr
    (add_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg m)) ht) hB.le


end Flows.Anosov.Flow.LeafDistance

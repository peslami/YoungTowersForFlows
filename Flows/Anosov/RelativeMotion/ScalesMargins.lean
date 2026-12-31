module

public import Flows.Anosov.Scales.ScalesBand

/-! # Margins of a band -/

@[expose] public section
open Set Metric
noncomputable section
namespace Flows.Anosov.Scales
open Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {n : ℕ} {l : ℝ}

/-- Band margins.
Record room for both directions of the passage. -/
structure Margins (B : Band P n l) (η : ℝ) : Prop where
  horizontal : coord B.S.f n '' Icc B.a B.b ⊆ ball 0 (B.S.W n).r
  vertical : coord B.S.g n '' Icc B.c B.d ⊆ ball 0 (B.S.W n).r
  narrow : ∀ x ∈ Icc B.a B.b, ∀ z ∈ Icc B.a B.b,
    dist (coord B.S.f n x) (coord B.S.f n z) < η
  short : ∀ y ∈ Icc B.c B.d, ∀ v ∈ Icc B.c B.d, dist y v < η
  height : ∀ x ∈ Icc B.a B.b, ∀ y ∈ Icc B.c B.d,
    A.act n (disk B.U.b (x,y)) ∈ (B.S.W n).core ∧
      |((B.S.W n).b (A.act n (disk B.U.b (x,y)))).2| < B.U.r

end Flows.Anosov.Scales

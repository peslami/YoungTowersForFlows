module

public import Flows.Anosov.Passages.TransverseNormalize
public import Flows.Anosov.Visits.TransverseMarginalComparison

/-! # Normalized marginal products on a rectangle -/

@[expose] public section
open Set Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Equilibrium
open Transverse Relative Visits

variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M} {U : Passage.Box A}
    {I J : Set ℝ} {ν σ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {m : Measure (ℝ × ℝ)} [IsFiniteMeasure m] {F : ℝ × ℝ → ℝ} {a b η : ℝ}

/-- Normalized box.
Preserve the interval estimates and each available length comparison under normalization. -/
theorem measured_box (hi : InBox μ U.b m)
    (h : Density m ν σ (labels U) (labels U) F a b)
    (hw : Weight (labels U ×ˢ labels U) η F) (he : 0 < η)
    (hu : IntervalBounds ν (labels U)) (hv : IntervalBounds σ (labels U))
    (hI : I ⊆ labels U) (hJ : J ⊆ labels U)
    (h₁ : OrdConnected I) (h₂ : OrdConnected J)
    (hx : (interior I).Nonempty) (hy : (interior J).Nonempty) :
    ∃ B : MeasuredBox μ U, B.m = m ∧
      B.ν = firstMarginal m I J (labels U) ∧ B.σ = secondMarginal m I J (labels U) ∧
      B.ν.real I = 1 ∧ B.σ.real J = 1 ∧ Weight (labels U ×ˢ labels U) η B.H ∧
      (LengthBounds ν (labels U) → LengthBounds B.ν (labels U)) ∧
      (LengthBounds σ (labels U) → LengthBounds B.σ (labels U)) := by
  have hp : 0 < ν.real I := by
    obtain ⟨_,_,_,_,_,_,_,_,g⟩ := hu
    exact (g I I h₁ h₁ Subset.rfl hI hx).1
  have hq : 0 < σ.real J := by
    obtain ⟨_,_,_,_,_,_,_,_,g⟩ := hv
    exact (g J J h₂ h₂ Subset.rfl hJ hy).1
  obtain ⟨h₃,h₄⟩ := compare_marginals h hI hJ h₁.measurableSet h₂.measurableSet hp hq
  obtain ⟨h₅,h₆,h₇,c,C,h'⟩ := h.normalize hw he hI hJ h₁.measurableSet h₂.measurableSet
    measurableSet_closedBall measurableSet_closedBall hp hq
  exact ⟨⟨m,_,_,inferInstance,inferInstance,inferInstance,hi,_,c,C,h₃.bounds hu,h₄.bounds hv,h'⟩,
    rfl,rfl,rfl,h₅,h₆,h₇,h₃.length,h₄.length⟩

end Flows.Anosov.Equilibrium

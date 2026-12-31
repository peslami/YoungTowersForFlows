module

public import Flows.Anosov.Equilibrium.AppendixIntrinsicLine

/-! # Constructing the leaf distance from an arclength parametrization -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Flow.RegularCurve
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a : ℝ} {γ : ℝ → M} {x y : ℝ}

/-- Ambient domination.
The estimate holds for either order of the two labels. -/
theorem ambient (h : A.RegularCurve γ) (x y : ℝ) :
    dist (γ x) (γ y) ≤ dist (A.arcCoord γ 0 x) (A.arcCoord γ 0 y) := by
  rcases lt_trichotomy x y with hxy|rfl|hxy
  · rw [(h.length_eq hxy).1]
    exact (h.length_eq hxy).2
  · simp
  rw [dist_comm,dist_comm (A.arcCoord γ 0 x),(h.length_eq hxy).1]
  exact (h.length_eq hxy).2

/-- Intrinsic metric on a parametrized line.
Measure the transported arc in its own signed length coordinate. -/
def intrinsic (h : A.RegularCurve γ) (hu : ∀ x, A.arcSpeed γ x = 1)
    (ha : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t)) :
    LeafDistance A ℝ a where
  point := γ
  d t x y := dist (A.arcCoord (A.act t ∘ γ) 0 x) (A.arcCoord (A.act t ∘ γ) 0 y)
  initial x y := by
    have hi : A.act 0 ∘ γ = γ := funext fun z => A.zero _
    simp [hi,arcCoord,funext hu]
  ambient t x y := (h.translate t).ambient x y
  contract s t hst x y := by
    rcases lt_trichotomy x y with hxy|rfl|hxy
    · rw [((h.translate s).length_eq hxy).1,((h.translate t).length_eq hxy).1]
      exact h.contract ha s t hst hxy
    · simp
    rw [dist_comm,dist_comm (A.arcCoord (A.act t ∘ γ) 0 x),
      ((h.translate s).length_eq hxy).1,((h.translate t).length_eq hxy).1]
    exact h.contract ha s t hst hxy

/-- Translation on the intrinsic metric.
No further regularity of the arclength change is needed. -/
theorem intrinsic_translation (h : A.RegularCurve γ) (hu : ∀ x, A.arcSpeed γ x = 1)
    (ha : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t)) (ha' : 0 < a) :
    (h.intrinsic hu ha).ArcTranslation := by
  apply LeafDistance.UnitLine.arc _ ha'
  exact ⟨h,hu,fun _ _ _ => rfl⟩

end Flows.Anosov.Flow.RegularCurve

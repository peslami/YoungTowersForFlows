module

public import Flows.Anosov.Passages.TransverseOrigins

/-! # Product formulas in both strong heights -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Transverse
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    {A : Flow M} {b : Chart M} {μ : Measure M} {m : Measure (ℝ × ℝ)}
    {S : Set Coordinates}

/-- Recentering on a rectangle.
Extend the translation measurably while preserving its values over the given labels. -/
theorem InBox.recenter (h : InBox μ b m) (R : Heights A b)
    (hs : MeasurableSet S) (hl : MapsTo Prod.fst S (R.I ×ˢ R.J))
    {f : ℝ × ℝ → ℝ} (hf : ∃ g, Measurable g ∧ EqOn g f (R.I ×ˢ R.J))
    (ht : MapsTo (shiftHeight f) S b.target) :
    μ ((fun z : Coordinates => A.act z.2 (A.act (f z.1) (disk b z.1))) '' S) =
      (m.prod volume) S := by
  obtain ⟨g,hg,he⟩ := hf
  have ht' : MapsTo (shiftHeight g) S b.target := by
    intro z hz
    change (z.1,z.2+g z.1) ∈ _
    rw [he (hl hz)]
    exact ht hz
  rw [← h.shift hg hs ht']
  congr 1
  apply image_congr
  intro z hz
  change A.act z.2 (A.act (f z.1) _) = b.symm (z.1,z.2+g z.1)
  rw [R.adapted.2.2.2.1 _ _ (ht' hz),he (hl hz),A.add]
  rfl

/-- Both strong origins.
Combine the two changes of height with the recovery formula for each origin. -/
theorem InBox.strong (h : InBox μ b m) (R : Heights A b)
    (hs : MeasurableSet S) (hl : MapsTo Prod.fst S (R.I ×ˢ R.J)) :
    (MapsTo (shiftHeight (Function.uncurry R.u)) S b.target →
      μ ((fun z : Coordinates => A.act z.2 (R.oU z.1.1 z.1.2)) '' S) = (m.prod volume) S) ∧
    (MapsTo (shiftHeight (Function.uncurry R.s)) S b.target →
      μ ((fun z : Coordinates => A.act z.2 (R.oS z.1.1 z.1.2)) '' S) = (m.prod volume) S) :=
  ⟨h.recenter R hs hl (measurable_origins R).1,h.recenter R hs hl (measurable_origins R).2⟩

end Flows.Anosov.Transverse

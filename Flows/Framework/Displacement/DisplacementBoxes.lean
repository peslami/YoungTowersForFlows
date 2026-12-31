module

public import Flows.Framework.Criteria.FullBox
public import Flows.Framework.Visits.VisitFamily

/-! # Boxes and displacement at an outer scale

The family of boxes, the gauge and the exceptional set are fixed
throughout a band of inner scales and for all visit weights.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
namespace Boxes
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {ν : Measure X} {m : Measure Y}
    {Z : Set X} {W : Set (X → ℝ≥0∞)} {C c γ b β α r ρ : ℝ}

/-- Data at one scale. The two factors of
each box are subsets of the future and past coordinates. -/
structure Data (X Y : Type*) where
  boxes : Set (Set X × Set Y)
  gauge : X → X → Y → ℝ≥0∞
  bad : Set (X × Y)

variable (D : Data X Y)

/-- Covered points. This union includes
points whose future is outside the distinguished set. -/
def Data.covered := ⋃ P ∈ D.boxes, P.1 ×ˢ P.2

/-- Normalized restriction. The pasts used
in the displacement lower bound lie in the second box factor. -/
noncomputable def pastMeasure (m : Measure Y) (V : Set Y) :=
  (m V)⁻¹ • m.restrict V

/-- Normalization. The stable restriction has
mass one for each positive box. -/
theorem past_mass [IsFiniteMeasure m] {V : Set Y} (hv : 0 < m V) :
    pastMeasure m V univ = 1 := by
  simp [pastMeasure,ENNReal.inv_mul_cancel hv.ne' (measure_ne_top m V)]

/-- Weighted size and measurability. The
exceptional set and the uncovered part of the distinguished set
obey the same bound for every weight in the fixed family. -/
structure Geometry (ν : Measure X) (m : Measure Y) (Z : Set X) (W : Set (X → ℝ≥0∞))
    (C α r : ℝ) (D : Data X Y) : Prop where
  countable : D.boxes.Countable
  measurable : ∀ P ∈ D.boxes, MeasurableSet P.1 ∧ MeasurableSet P.2
  positive : ∀ P ∈ D.boxes, 0 < ν P.1 ∧ 0 < m P.2
  disjoint : D.boxes.PairwiseDisjoint (fun P => P.1 ×ˢ P.2)
  gauge : Measurable fun p : X × X × Y => D.gauge p.1 p.2.1 p.2.2
  uncovered : ∀ w ∈ W, ((ν.withDensity w).prod m) ((Z ×ˢ univ) \ D.covered) ≤
    ENNReal.ofReal (C * r ^ α)
  exceptional : ∀ w ∈ W, ((ν.withDensity w).prod m) D.bad ≤ ENNReal.ofReal (C * r ^ α)

/-- Pair estimates. For two fixed futures
integrate in the past and then in the replacement past. The
last clause allows either endpoint to be exceptional. -/
structure Pair (B : BranchData X Y ι) (m : Measure Y) (D : Data X Y)
    (C b β r : ℝ) (x z : X) : Prop where
  bound : ∀ P ∈ D.boxes, x ∈ P.1 → z ∈ P.1 → ∀ᵐ y ∂m, y ∈ P.2 → ∀ᵐ v ∂m, v ∈ P.2 →
    magnitude B.shift x z y v ≤ ENNReal.ofReal C * D.gauge x z y
  strip : ∀ i, ∀ᵐ y ∂m, D.gauge (B.inverse i x) (B.inverse i z) y ≤
    ENNReal.ofReal b * D.gauge x z (B.stable i y) + ENNReal.ofReal (C * r ^ (1 + 2*β))
  change : ∀ i, ∀ P ∈ D.boxes, x ∈ P.1 → z ∈ P.1 →
    ∀ᵐ y ∂m, B.stable i y ∈ P.2 → ∀ᵐ v ∂m, v ∈ P.2 →
      D.gauge (B.inverse i x) (B.inverse i z) y ≤
        ENNReal.ofReal b * D.gauge x z v + ENNReal.ofReal (C * r ^ (1 + 2*β))
  separation : ∀ᵐ y ∂m, D.gauge x z y ≤ ENNReal.ofReal (r ^ (1 - 2*β)) →
    (∃ P ∈ D.boxes, (x,y) ∈ P.1 ×ˢ P.2 ∧ (z,y) ∈ P.1 ×ˢ P.2) ∨
    ((x,y) ∉ D.covered ∧ (z,y) ∉ D.covered) ∨ (x,y) ∈ D.bad ∨ (z,y) ∈ D.bad

end Boxes
end Flows.Framework

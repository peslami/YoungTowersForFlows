module

public import Flows.Framework.Displacement.DisplacementBoxes

/-! # Displacement and coherence on a band of scales -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
namespace Boxes
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {ν : Measure X} {m : Measure Y}
    {Z : Set X} {W : Set (X → ℝ≥0∞)} {C c γ b β α r ρ : ℝ}

/-- Pairs followed backwards. The relation
is tested after every finite continuation, including the empty
one. This matters for pairs supported on sets of product measure
zero. -/
def Follows (B : BranchData X Y ι) (m : Measure Y) (D : Data X Y)
    (C b β r : ℝ) (x z : X) : Prop :=
  ∀ w : List ι, Pair B m D C b β r (B.back w x) (B.back w z)

/-- Triples for one box. The endpoint
inequalities extend to arbitrary Borel tests since both endpoints
lie in the future factor. The two pasts in the lower bound use
the product of two copies of the normalized restriction. -/
structure Witness (B : BranchData X Y ι) (ν : Measure X) (m : Measure Y)
    (Z : Set X) (W : Set (X → ℝ≥0∞)) (D : Data X Y) (P : Set X × Set Y)
    (C c γ b β r ρ : ℝ) (σ : TripleMeasures X) : Prop where
  estimates : EndpointBounds B.shift ν (pastMeasure m P.2) (Z ∩ P.1) W C c γ ρ σ
  support : ∀ᵐ z ∂ν.restrict (Z ∩ P.1), ∀ᵐ t ∂σ z, t.1 ∈ P.1 ∧ t.2.1 ∈ P.1
  size : ∀ᵐ z ∂ν.restrict (Z ∩ P.1), ∀ᵐ t ∂σ z, ∀ᵐ y ∂m.restrict P.2,
    D.gauge z t.1 y ≤ ENNReal.ofReal (C * ρ * (t.2.2 : ℝ)) ∧
    D.gauge t.1 t.2.1 y ≤ ENNReal.ofReal (C * ρ)
  follows : ∀ᵐ z ∂ν.restrict (Z ∩ P.1), ∀ᵐ t ∂σ z,
    Follows B m D C b β r z t.1 ∧ Follows B m D C b β r t.1 t.2.1

/-- Band at a fixed outer scale. The pair
estimates hold off null sets and also along the pairs used in
each box, with the latter requirement included in the witnesses. -/
structure Band (B : BranchData X Y ι) (ν : Measure X) (m : Measure Y)
    (Z : Set X) (W : Set (X → ℝ≥0∞)) (C c γ b β α r : ℝ) (D : Data X Y) : Prop where
  geometry : Geometry ν m Z W C α r D
  pairs : ∀ᵐ x ∂ν, ∀ᵐ z ∂ν, Pair B m D C b β r x z
  triples : ∀ ρ : ℝ, (∃ n : ℕ, ρ = (1/2 : ℝ)^n) →
    ρ ∈ Icc (r ^ (1+β)) (r ^ (1-β)) → ∀ P ∈ D.boxes,
    ∃ σ, Witness B ν m Z W D P C c γ b β r ρ σ

/-- Displacement conditions. Fix the visit
family before choosing the outer scale. The same constants apply
throughout every band. -/
structure Conditions (B : BranchData X Y ι) (F : X → X) (ν : Measure X) (m : Measure Y)
    (Z : Set X) (V : Visits.Family F Z ν) (C c γ b β α : ℝ) : Prop where
  measurable : MeasurableSet Z
  positive : 0 < ν Z
  upper : 0 < C
  lower : 0 < c
  tail : 0 < γ
  factor : b < 1
  width : 0 < β ∧ β < 1/4
  decay : 0 < α
  bands : SmallDyadic fun r => ∃ D, Band B ν m Z V.densities C c γ b β α r D

end Boxes
end Flows.Framework

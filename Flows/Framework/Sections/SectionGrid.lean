module

public import Flows.Framework.Sections.SectionGridMass

/-! # The measured section and its two coordinate systems -/

@[expose] public section
open Flows.Framework.SectionCube (Tests)
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid
universe u v
variable {M : Type*} [MeasurableSpace M]

/-- Measured section. Retain the section and its
regular subset separately for applying local chart bounds. -/
structure Surface (M : Type*) [MeasurableSpace M] where
  base : Set M
  good : Set M
  μ : Measure M

/-- Section domain. -/
def carrier (S : Surface M) := S.base

/-- Regular points under consideration. -/
def admissible (S : Surface M) := S.good

/-- Section measure. -/
def area (S : Surface M) := S.μ

variable {S : Surface M}

/-- Section product with a time shift.
Use the whole supported future space and the original past space. -/
structure Region (S : Surface M) where
  Q : Set M
  measurable : MeasurableSet Q
  positive : 0 < area S Q
  inside : Q ⊆ admissible S
  I : Type u
  J : Type v
  [spaceI : MeasurableSpace I]
  [spaceJ : MeasurableSpace J]
  chart : I × J ≃ᵐ Q
  first : Measure I
  second : Measure J
  shift : I → J → ℝ

attribute [instance] Region.spaceI Region.spaceJ

namespace Region
variable (A : Region S)

/-- Section state of a pair. -/
def point (p : A.I × A.J) : M := (A.chart p).val

/-- Circuit in the product. -/
def circuit := displacement A.shift

/-- Normalized area. -/
def mass := (area S A.Q)⁻¹ • (area S).comap A.point

/-- Density bounds for the supported product. -/
def Density (H : A.I × A.J → ℝ) (C : ℝ) : Prop :=
  A.first univ = 1 ∧ A.second univ = 1 ∧ Measurable H ∧
  (∀ p, C⁻¹ ≤ H p ∧ H p ≤ C) ∧
  A.mass = (A.first.prod A.second).withDensity (fun p => ENNReal.ofReal (H p))

/-- Chart image. -/
theorem point_regular (p : A.I × A.J) : A.point p ∈ admissible S :=
  A.inside (A.chart p).property

/-- Borel embedding. -/
theorem embedded : MeasurableEmbedding A.point :=
  (MeasurableEmbedding.subtype_coe A.measurable).comp A.chart.measurableEmbedding

/-- Area of a product subset. -/
theorem area_image {Z : Set (A.I × A.J)} :
    A.mass Z = (area S A.Q)⁻¹ * area S (A.point '' Z) := by
  rw [mass,smul_apply,smul_eq_mul,A.embedded.comap_apply]

/-- Normalized real area. -/
theorem normalized_area (Z : Set (A.I × A.J)) :
    A.mass.real Z = ((area S).real A.Q)⁻¹ * (area S).real (A.point '' Z) := by
  rw [measureReal_def,A.area_image,ENNReal.toReal_mul,ENNReal.toReal_inv]
  rfl

end Region

/-- One coordinate space. -/
abbrev Axis (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- Product chart space. -/
abbrev Space (d : ℕ) := Axis d × Axis d

variable {d : ℕ} [MetricSpace M]

/-- A fixed chart of the section.
Both metric comparisons refer to the section itself. -/
structure CoordinatesMap (d : ℕ) (S : Surface M) (K : ℝ) where
  domain : Set M
  target : Set (Space d)
  source_open : IsOpen domain
  target_open : IsOpen target
  coord : M → Space d
  bijection : BijOn coord (domain ∩ carrier S) target
  bound : ∀ p ∈ domain ∩ carrier S, ∀ q ∈ domain ∩ carrier S,
    dist (coord p) (coord q) ≤ K * dist p q ∧ dist p q ≤ K * dist (coord p) (coord q)

/-- Closed coordinate cube. -/
def cube {d : ℕ} (p : Space d) (e : ℝ) : Set (Space d) :=
  {q | ∀ i, q.1 i ∈ Icc (p.1 i) (p.1 i + e) ∧ q.2 i ∈ Icc (p.2 i) (p.2 i + e)}

/-- Controlled affine reading. -/
structure Affine (d : ℕ) (K : ℝ) where
  linear : Space d ≃ₗ[ℝ] Space d
  origin : Space d
  upper : ∀ p, ‖linear p‖ ≤ K * ‖p‖
  lower : ∀ p, ‖p‖ ≤ K * ‖linear p‖

/-- Displacement in affine coordinates. -/
def Affine.coord {K : ℝ} (f : Affine d K) (p : Space d) := f.linear (p - f.origin)


/-- Chart density bounds on Borel subsets. -/
def CoordinatesMap.Density {K : ℝ} (U : CoordinatesMap d S K) (L : ℝ) : Prop :=
  ∀ D ⊆ U.target, MeasurableSet D →
    (area S).real ((U.domain ∩ carrier S) ∩ U.coord ⁻¹' D) ∈
      Icc (L⁻¹ * volume.real D) (L * volume.real D)

end Flows.Framework.SectionGrid

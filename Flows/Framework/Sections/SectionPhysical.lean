module

public import Flows.Framework.Sections.SectionGridLocal

/-! # The original and supported section products -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical
noncomputable section
namespace Flows.Framework
variable {S X Y : Type*} [MeasurableSpace S]

namespace SectionAgreement
variable {A : SectionAgreement S}

namespace Product
variable {D : A.Product X Y} {f : S → S} {n : ℕ}
    {x z u w : X} {y v y' v' : Y}
variable [MeasurableSpace X] [MeasurableSpace Y] {i : ℕ × ℕ}
    {μ : Measure S} {ν : Measure X} {m : Measure Y}
open Filter Topology
open scoped ENNReal
variable {M : Type*} [MeasurableSpace M] [MetricSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S} {g : S → S} {lam C K L ζ : ℝ}
variable [MetricSpace X] [MetricSpace Y]
namespace TowerData
variable (t : D.TowerData P μ ν m)
variable [BorelSpace X] [BorelSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    [SecondCountableTopology X]
variable (w : ν.support) (v : Y)
open SectionGrid
variable (Z : Set M) (he : MeasurableEmbedding P.embed)

/-- The full section and its regular part. -/
def surface (P : SectionMap ψ S) (μ : Measure S) (Z : Set M) : Surface M :=
  ⟨Z,range P.embed,μ.map P.embed⟩

/-- Temporal displacement on the original product.
Follow the unstable, stable, unstable and stable plaques in this order. -/
def temporal (t : D.TowerData P μ ν m) (x z : X) (y v : Y) :=
  D.backwardTime P t.g y x z + roofSum P.f P.τ (D.point (z,y)) (D.point (z,v)) +
    D.backwardTime P t.g v z x + roofSum P.f P.τ (D.point (x,v)) (D.point (x,y))

include he in
/-- Mass of the embedded supported rectangle. -/
theorem physical_mass :
    μ.map P.embed (range (P.embed ∘ (t.words.chart t.joint.equiv).point)) =
      μ (range D.point) := by
  rw [range_comp,he.map_apply,Set.preimage_image_eq _ he.injective,
    t.words.mass_chart t.joint.equiv]

/-- Section chart with supported futures.
The embedding into the ambient metric space is unchanged. -/
abbrev region (he : MeasurableEmbedding P.embed) : Region (surface P μ Z) where
  Q := range (P.embed ∘ (t.words.chart t.joint.equiv).point)
  measurable := (he.comp t.joint.equiv.embedding).measurableSet_range
  positive := (pos_iff_ne_zero.mpr t.joint.positive).trans_eq (t.physical_mass he).symm
  inside := range_comp_subset_range _ _
  I := ν.support
  J := Y
  chart := (he.comp t.joint.equiv.embedding).equivRange
  first := ν.comap Subtype.val
  second := m
  shift := (t.origins w v).shift

/-- Reading the physical point. -/
theorem region_point (p : ν.support × Y) :
    (t.region w v Z he).point p = P.embed (D.point (p.1.val,p.2)) := by
  change ((he.comp t.joint.equiv.embedding).equivRange p).val = _
  rw [MeasurableEmbedding.equivRange_apply]
  rfl

/-- The section metric agrees with the contraction metric. -/
theorem region_distance :
    (t.region w v Z he).distance = Kept.distance D P ν := by
  funext x z y
  unfold Region.distance Kept.distance
  exact congrArg₂ dist (t.region_point w v Z he (x,y)) (t.region_point w v Z he (z,y))

end TowerData
end Product
end SectionAgreement
end Flows.Framework

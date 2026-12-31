module

public import Flows.Anosov.Plante.PlantePlaneFiber
public import Mathlib.Topology.Covering.Quotient

/-! # The development as a covering map -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
open Plane
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
section
open Development
variable (D : G.Development)

/-- Development onto its range.
Restrict the codomain to the chosen component. -/
def Development.cover := Set.rangeFactorization D.π

/-- Quotient property.
Use openness and surjectivity onto the range. -/
theorem Development.quotient : Topology.IsQuotientMap D.cover :=
  (D.opened.codRestrict (mem_range_self (f := D.π))).isQuotientMap
    D.cont.rangeFactorization rangeFactorization_surjective

/-- Transitivity on each fiber.
Translate by the difference of two representatives. -/
theorem Development.transitive {u v : E} :
    D.cover u = D.cover v ↔ u ∈ AddAction.orbit D.periods v := by
  rw [← Subtype.val_inj]
  change D.π u = D.π v ↔ ∃ z : D.periods, (z:E) + v = u
  rw [D.fiber]
  constructor
  · exact fun h => ⟨⟨u-v,h⟩,sub_add_cancel u v⟩
  rintro ⟨z,rfl⟩
  rw [add_sub_cancel_right]
  exact z.property

/-- Quotient covering.
Use the period group action and local injectivity. -/
theorem Development.quotient_cover : IsAddQuotientCoveringMap D.cover D.periods where
  toIsQuotientMap := D.quotient
  continuous_const_vadd z := continuous_const.add continuous_id
  apply_eq_iff_mem_orbit := D.transitive
  disjoint u := by
    obtain ⟨V,hV,hi⟩ := D.injective u
    refine ⟨V,hV,?_⟩
    rintro z ⟨_,⟨x,hx,rfl⟩,hy⟩
    have he : (z:E) + x = x :=
      hi hy hx (by change D.π ((z:E) + x) = _; rw [add_comm]; exact z.property x)
    exact Subtype.ext (add_right_cancel (he.trans (zero_add x).symm))

/-- Covering property.
Apply the quotient covering criterion. -/
theorem Development.covers : IsCoveringMap D.cover := D.quotient_cover.isCoveringMap

/-- Compact image of the development.
The component is closed in the compact section. -/
theorem Development.compact : IsCompact (range D.π) := by
  let := isCompact_iff_compactSpace.mp (G.level_compact 0)
  rw [D.image]
  exact isClosed_connectedComponent.isCompact

/-- Compact range for periodic functions.
Descend a continuous function through the quotient. -/
theorem Development.compact_image {Y : Type} [TopologicalSpace Y] {f : E → Y}
    (h : Continuous f) (hp : ∀ v ∈ D.periods, Function.Periodic f v) :
    IsCompact (range f) := by
  let := isCompact_iff_compactSpace.mp D.compact
  let k := Function.surjInv D.quotient.surjective
  have he : (f ∘ k) ∘ D.cover = f := by
    ext u
    have hi : D.cover (k (D.cover u)) = D.cover u :=
      Function.rightInverse_surjInv _ _
    have ht := hp _ (D.fiber.mp (congrArg Subtype.val hi)) u
    rwa [add_sub_cancel] at ht
  have hc : Continuous (f ∘ k) := D.quotient.continuous_iff.mpr (he.symm ▸ h)
  rw [← he,Function.Surjective.range_comp D.quotient.surjective]
  exact isCompact_range hc

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral

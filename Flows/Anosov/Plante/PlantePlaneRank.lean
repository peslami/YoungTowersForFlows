module

public import Flows.Anosov.Plante.PlantePlaneCovering
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Normed.Group.Quotient

/-! # The period lattice -/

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

/-- Discreteness of periods.
Use injectivity of the development near zero. -/
instance Development.discrete : DiscreteTopology D.periods := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  rw [isOpen_induced_iff]
  obtain ⟨V,hV,hi⟩ := D.injective 0
  refine ⟨interior V,isOpen_interior,?_⟩
  have h₀ := mem_interior_iff_mem_nhds.mpr hV
  ext z
  change (z:E) ∈ interior V ↔ z = 0
  constructor
  · intro hz
    exact Subtype.ext (hi (interior_subset hz) (mem_of_mem_nhds hV)
      (D.fiber.mpr (by rw [AddSubgroup.coe_zero,sub_zero]; exact z.property)))
  rintro rfl
  exact h₀

/-- Discreteness of the integer module.
Transfer the subgroup topology to the integer submodule. -/
instance Development.discrete_module : DiscreteTopology D.periods.toIntSubmodule := D.discrete

/-- Full real span.
The quotient by a proper span would be a noncompact normed space with compact image. -/
theorem Development.full : Submodule.span ℝ (D.periods : Set E) = ⊤ := by
  let P := Submodule.span ℝ (D.periods : Set E)
  have : IsClosed (P : Set E) := P.isClosed_of_finiteDimensional
  have hc : Continuous P.mkQ := P.mkQ.continuous_of_finiteDimensional
  have hi := D.compact_image hc (by
    intro v hv x
    have he : P.mkQ v = 0 := Submodule.Quotient.mk_eq_zero P |>.mpr (Submodule.subset_span hv)
    rw [map_add,he,add_zero])
  rw [P.mkQ_surjective.range_eq] at hi
  apply eq_top_iff.mpr
  intro v _
  by_contra hv
  have hn : P.mkQ v ≠ 0 := mt (Submodule.Quotient.mk_eq_zero P).mp hv
  let : Nontrivial (E ⧸ P) := ⟨_,_,hn⟩
  exact NoncompactSpace.noncompact_univ hi

/-- Full lattice.
Combine discreteness with the span identity. -/
instance Development.lattice : IsZLattice ℝ D.periods.toIntSubmodule := ⟨D.full⟩

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral

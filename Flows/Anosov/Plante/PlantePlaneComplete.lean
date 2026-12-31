module

public import Flows.Anosov.Plante.PlantePlaneMatrix

/-! # The torus model from a developing map -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
open Plane
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}

/-- Torus model of a section component.
Combine the period basis and the lifted return with its integer action. -/
theorem toral (G : F.Integral) (ht : A.TopMixing) : G.Toral := by
  intro x
  obtain ⟨D,hd⟩ := development ht x
  obtain ⟨L⟩ := D.exists_lift
  let u := L.matrix (1,0)
  let v := L.matrix (0,1)
  refine ⟨D.standard,⟨0,by simpa [Development.standard] using hd⟩,
    ⟨D.standard_param,D.standard_open,↑L.n,by exact_mod_cast L.positive,
      L.conjugate,D.plane.symm.continuous.comp (L.cont.comp D.plane.continuous),
      L.intertwines,u.1,v.1,u.2,v.2,?_,L.determinant⟩⟩
  intro y m k
  rw [L.equivariant,L.entries]

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral

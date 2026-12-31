module

public import Flows.Anosov.Plante.PlantePlaneOpen

/-! # Image of the development -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Plane.Centered
variable {X : Type} [MetricSpace X] (D : Centered X)
    {p q : Frame X} {u v : E}

/-- Disjointness of distinct images.
Any intersection gives global coincidence up to signed translation. -/
theorem dev_disjoint (h : p.1 ∉ range (D.develop q)) :
    Disjoint (range (D.develop p)) (range (D.develop q)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,rfl⟩ ⟨v,he⟩
  obtain ⟨s,hs⟩ := D.coincidence he.symm
  have h₀ := hs (-u)
  rw [add_neg_cancel,dev_zero] at h₀
  exact h ⟨_,h₀.symm⟩

/-- Closed image.
Cover the complement by disjoint open images. -/
theorem dev_closed (p : Frame X) : IsClosed (range (D.develop p)) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let q : Frame X := (x,unit)
  have he : x ∈ range (D.develop q) := ⟨0,D.dev_zero _⟩
  exact mem_of_superset ((D.dev_open q).isOpen_range.mem_nhds he)
    (disjoint_left.mp (D.dev_disjoint (p := q) hx))

/-- Image component.
Use connectedness of the plane and the open and closed image. -/
theorem dev_range (p : Frame X) : range (D.develop p) = connectedComponent p.1 := by
  have h₀ : p.1 ∈ range (D.develop p) := ⟨0,D.dev_zero _⟩
  have hc : IsClopen (range (D.develop p)) :=
    ⟨D.dev_closed p,(D.dev_open p).isOpen_range⟩
  exact subset_antisymm ((isPreconnected_range (D.dev_continuous p)).subset_connectedComponent h₀)
    (hc.connectedComponent_subset h₀)

end Flows.Anosov.Plane.Centered

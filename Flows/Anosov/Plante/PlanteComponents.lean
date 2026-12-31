module

public import Flows.Anosov.Plante.PlanteManifold
public import Mathlib.Data.Fintype.Pigeonhole

/-! # Returns to a connected component -/

@[expose] public section
open Manifold Set Filter Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral} {b : Chart M} {i : ι} {p : M}

/-- Open components.
Use local connectedness in surface coordinates. -/
theorem component_open (x : G.level 0) : IsOpen (connectedComponent x) := by
  let := G.charted
  let : LocallyConnectedSpace (G.level 0) := ChartedSpace.locallyConnectedSpace (ℝ × ℝ) _
  exact isOpen_connectedComponent

/-- Finite set of representatives.
Take a finite subcover by connected components. -/
theorem representatives (G : F.Integral) :
    ∃ s : Finset (G.level 0), ∀ x : G.level 0, ∃ y : s, x ∈ connectedComponent y.val := by
  let := isCompact_iff_compactSpace.mp (G.level_compact 0)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover connectedComponent
    (fun x : G.level 0 => component_open x) (fun x _ => mem_iUnion.mpr ⟨x,mem_connectedComponent⟩)
  refine ⟨t,fun x => ?_⟩
  obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact ⟨⟨y,hy⟩,hx⟩

/-- Repeated components.
Apply the pigeonhole principle to iterates of the point. -/
theorem repeats (x : G.level 0) :
    ∃ n : ℤ, 0 < n ∧ G.moveInt n x ∈ connectedComponent x := by
  obtain ⟨s,h⟩ := G.representatives
  choose f hf using fun m : ℕ => h (G.moveInt m x)
  have aux (m n : ℕ) (hm : m < n) (he : f m = f n) :
      ∃ k : ℤ, 0 < k ∧ G.moveInt k x ∈ connectedComponent x := by
    have h₁ := hf m
    rw [he,connectedComponent_eq (hf n)] at h₁
    have h₂ := (G.moveInt_continuous (-(m:ℤ))).mapsTo_connectedComponent _ h₁
    rw [moveInt_add,moveInt_add,neg_add_cancel,moveInt_zero] at h₂
    exact ⟨-(m:ℤ)+n,by omega,(connectedComponent_eq_iff_mem.mp (connectedComponent_eq h₂))⟩
  obtain ⟨m,n,hm,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases hm.lt_or_gt with h|h
  · exact aux m n h he
  · exact aux n m h he.symm

/-- Two-sided component return.
Invert a positive iterate that returns the point to its component. -/
theorem component_return (x : G.level 0) :
    ∃ n : ℤ, 0 < n ∧ MapsTo (G.moveInt n) (connectedComponent x) (connectedComponent x) ∧
      MapsTo (G.moveInt (-n)) (connectedComponent x) (connectedComponent x) := by
  obtain ⟨n,hn,hx⟩ := repeats x
  have h₁ := (G.moveInt_continuous n).mapsTo_connectedComponent x
  have h₂ := (G.moveInt_continuous (-n)).mapsTo_connectedComponent (G.moveInt n x)
  rw [moveInt_add,neg_add_cancel,moveInt_zero] at h₂
  rw [← connectedComponent_eq hx] at h₁ h₂
  exact ⟨n,hn,h₁,h₂⟩

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral

import Flows.Billiards3D.Tiles.TileFlatCell

/-! # TileInset -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {e b : ℝ}
variable {p x y : Coordinates} {s t : ℝ}

/-- Removing the same margin at each face
leaves a concentric closed cube. -/
def inset (p : Coordinates) (e s : ℝ) :=
  cube (WithLp.toLp 2 (fun i => p.1 i + s),WithLp.toLp 2 (fun i => p.2 i + s)) (e-2*s)

/-- Coordinate bounds for the remaining cube. -/
theorem mem_inset : x ∈ inset p e s ↔ ∀ i,
    x.1 i ∈ Icc (p.1 i+s) (p.1 i+e-s) ∧ x.2 i ∈ Icc (p.2 i+s) (p.2 i+e-s) := by
  apply forall_congr'
  intro i
  change x.1 i ∈ Icc (p.1 i+s) (p.1 i+s+(e-2*s)) ∧
    x.2 i ∈ Icc (p.2 i+s) (p.2 i+s+(e-2*s)) ↔ _
  rw [show p.1 i+s+(e-2*s) = p.1 i+e-s by ring,show p.2 i+s+(e-2*s) = p.2 i+e-s by ring]

/-- Inset subset. -/
theorem inset_subset (hs : 0 ≤ s) : inset p e s ⊆ cube p e := by
  intro x hx i
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := mem_inset.mp hx i
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- A displacement loses at most its size from
the margin at every face. -/
theorem inset_transfer (hx : x ∈ inset p e s) (hd : dist x y ≤ s-t) :
    y ∈ inset p e t := by
  rw [Prod.dist_eq,max_le_iff] at hd
  apply mem_inset.mpr
  intro i
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := mem_inset.mp hx i
  have hu := (PiLp.dist_apply_le x.1 y.1 i).trans hd.1
  have hv := (PiLp.dist_apply_le x.2 y.2 i).trans hd.2
  rw [Real.dist_eq,abs_le] at hu hv
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

end Flows.Billiards3D.Section.Tiles

import Flows.Billiards3D.Chains.GridAxis

/-! # Four scalar coordinates and their midpoint cubes -/
open Finset Set
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Grid
open Pencil
local notation "Z" => Plane × Plane
variable {k : ℕ} {d : ℝ}

def component (x : Z) (j : Fin 4) : ℝ :=
  Sum.elim (fun i => x.1 i) (fun i => x.2 i) (finSumFinEquiv.symm j : Fin 2 ⊕ Fin 2)

def vector (f : Fin 4 → ℝ) : Z :=
  (WithLp.toLp 2 (fun i => f (finSumFinEquiv (.inl i : Fin 2 ⊕ Fin 2))),
   WithLp.toLp 2 (fun i => f (finSumFinEquiv (.inr i : Fin 2 ⊕ Fin 2))))

@[simp] theorem component_vector (f : Fin 4 → ℝ) (j : Fin 4) : component (vector f) j = f j := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).surjective j
  unfold component
  rw [Equiv.symm_apply_apply]
  cases i <;> rfl

theorem in_cube {w z : Z} {h : ℝ} :
    w ∈ openCube z h ↔ ∀ j : Fin 4, |component w j - component z j| < h/2 := by
  constructor
  · intro hw j
    obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).surjective j
    unfold component
    rw [Equiv.symm_apply_apply]
    cases i with
    | inl i => exact (hw i).1
    | inr i => exact (hw i).2
  intro hw i
  have h₁ := hw (finSumFinEquiv (.inl i : Fin 2 ⊕ Fin 2))
  have h₂ := hw (finSumFinEquiv (.inr i : Fin 2 ⊕ Fin 2))
  unfold component at h₁ h₂
  rw [Equiv.symm_apply_apply] at h₁ h₂
  exact ⟨h₁,h₂⟩

def center (z : Z) (d : ℝ) (x : Vertex k) :=
  vector fun j => axisCenter (component z j) d (x j)

def tile (z : Z) (d : ℝ) (x : Vertex k) :=
  openCube (center z d x) (2*d/k)

theorem in_tile {w z : Z} {x : Vertex k} :
    w ∈ tile z d x ↔ ∀ j : Fin 4, |component w j - axisCenter (component z j) d (x j)| < (2*d/k)/2 := by
  simp only [tile,center,in_cube,component_vector]

theorem cover (z : Z) (hd : 0 < d) (hk : 0 < k) :
    openCube z d ⊆ ⋃ x : Vertex k, tile z d x := by
  intro w hw
  choose x hx using fun i => axis_cover hd hk (in_cube.mp hw i)
  exact mem_iUnion.mpr ⟨x,in_tile.mpr hx⟩

theorem inside (z : Z) (hd : 0 < d) (hk : 2 ≤ k) (x : Vertex k) :
    tile z d x ⊆ openCube z (2*d) :=
  fun _ hw => in_cube.mpr fun i => axis_inside hd hk (x i) (in_tile.mp hw i)

end Flows.Billiards3D.Section.Polygon.Grid

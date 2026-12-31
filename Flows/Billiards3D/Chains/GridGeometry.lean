import Flows.Billiards3D.Chains.GridCubes
import Flows.Billiards3D.FluxCharts.Overlap
/-! # Uniform multiplicity and overlap of neighboring cubes -/
open Finset Set
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Grid
open Pencil
local notation "Z" => Plane × Plane
variable {k : ℕ} {d : ℝ}

theorem common (z : Z) (hd : 0 < d) (hk : 0 < k) {x y : Vertex k} (ha : adj x y) :
    ∃ w, openCube w ((2*d/k)/2) ⊆ tile z d x ∩ tile z d y := by
  let w := vector (fun i => (component (center z d x) i + component (center z d y) i)/2)
  refine ⟨w,?_⟩
  intro p hp
  have e (i : Fin 4) := axis_common (component z i) hd hk (ha i)
  have h (i : Fin 4) :
      |component p i - axisCenter (component z i) d (x i)| < (2*d/k)/2 ∧
      |component p i - axisCenter (component z i) d (y i)| < (2*d/k)/2 := by
    have hh := in_cube.mp hp i
    simp only [w,center,component_vector,abs_lt] at hh
    have he := abs_le.mp (e i)
    rw [abs_lt,abs_lt]
    constructor <;> constructor <;> linarith
  exact ⟨in_tile.mpr (fun i => (h i).1),in_tile.mpr (fun i => (h i).2)⟩

def parity (x : Vertex k) : Vertex 2 :=
  fun i => ⟨(x i).val % 2,Nat.mod_lt _ (by norm_num)⟩

theorem overlap (z : Z) (hd : 0 < d) (hk : 0 < k) :
    BoundedOverlap (Finset.univ : Finset (Vertex k)) (tile z d) 16 := by
  classical
  intro p
  let A := Finset.univ.filter (fun i : Vertex k => p ∈ tile z d i)
  have h : A.card ≤ (Finset.univ : Finset (Vertex 2)).card := by
    apply Finset.card_le_card_of_injOn parity (fun _ _ => Finset.mem_univ _)
    intro i hi j hj e
    have hi' := in_tile.mp (Finset.mem_filter.mp hi).2
    have hj' := in_tile.mp (Finset.mem_filter.mp hj).2
    funext r
    apply Fin.ext
    have h₁ := axis_overlap hd hk (hi' r) (hj' r)
    have h₂ := axis_overlap hd hk (hj' r) (hi' r)
    have he : (i r).val % 2 = (j r).val % 2 := congrArg Fin.val (congrFun e r)
    omega
  have hc : A.card ≤ 16 := by simpa [Vertex] using h
  simp only [Set.indicator,Finset.sum_boole]
  exact_mod_cast hc
end Flows.Billiards3D.Section.Polygon.Grid

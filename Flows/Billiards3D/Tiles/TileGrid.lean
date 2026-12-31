import Flows.Billiards3D.Tiles.TilePlaneVolume

/-! # TileGrid -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {e b : ℝ}

/-- Integer indices for a plane square and a
four-dimensional half-open cube. -/
abbrev Index := Fin 2 → ℤ
/-- Corner. -/
def corner (b : ℝ) (i : Index) : Plane := WithLp.toLp 2 (fun j => i j * b)
/-- Locate. -/
def locate (b : ℝ) (x : Plane) : Index := fun j => ⌊x j / b⌋
/-- Base. -/
def base (e : ℝ) (i : Index × Index) : Coordinates := (corner e i.1,corner e i.2)
/-- Cell. -/
def cell (e : ℝ) (i : Index × Index) := square (corner e i.1) e ×ˢ square (corner e i.2) e

/-- Each point has a unique grid index, including
points on the faces of the squares. -/
theorem square_iff (hb : 0 < b) (x : Plane) (i : Index) :
    x ∈ square (corner b i) b ↔ locate b x = i := by
  rw [funext_iff]
  apply forall_congr'
  intro j
  change x j ∈ Ico ((i j : ℝ)*b) ((i j : ℝ)*b+b) ↔ ⌊x j / b⌋ = i j
  rw [Int.floor_eq_iff,le_div_iff₀ hb,div_lt_iff₀ hb,add_mul,one_mul]
  rfl

/-- The half-open grid covers and has no overlap. -/
theorem cell_iff (he : 0 < e) (x : Coordinates) (i : Index × Index) :
    x ∈ cell e i ↔ (locate e x.1,locate e x.2) = i := by
  rw [cell,mem_prod,square_iff he,square_iff he,Prod.ext_iff]

/-- Cell partition. -/
theorem cell_partition (he : 0 < e) :
    (⋃ i, cell e i) = univ ∧ Pairwise (fun i j => Disjoint (cell e i) (cell e j)) := by
  constructor
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_,(cell_iff he x _).mpr rfl⟩
  intro i j hij
  exact disjoint_left.mpr fun _ hx hy => hij (((cell_iff he _ _).mp hx).symm.trans
    ((cell_iff he _ _).mp hy))

/-- The closed cube of Q7 contains its grid cell. -/
theorem cell_subset (e : ℝ) (i : Index × Index) : cell e i ⊆ cube (base e i) e := by
  intro x hx j
  exact ⟨⟨(hx.1 j).1,(hx.1 j).2.le⟩,⟨(hx.2 j).1,(hx.2 j).2.le⟩⟩

end Flows.Billiards3D.Section.Tiles

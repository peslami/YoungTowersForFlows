import Flows.Billiards3D.Chains.ChartBounds
import Flows.Billiards3D.Chains.GridGeometry
/-! # A single index type for all scales -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Patch
open ChartFlux Pencil Metric Curvature Grid
local notation "Z" => Plane × Plane

variable {T : Table} {m : Fin T.k} {F G : Frame} {z y : Z} {V W : Set (Z)}
  {e d h K α ε L U : ℝ} {n k : ℕ}
local notation "sectionMass" => T.muFlat (offset T)

abbrev Tags := Σ k : ℕ, Vertex k

def cells (T : Table) (m : Fin T.k) (F G : Frame) (z : Z) (d : ℝ) (i : Tags) :=
  box T m F G (tile z d i.2)

def tag (k : ℕ) : Vertex k ↪ Tags := ⟨Sigma.mk k,fun _ _ h => by simpa using h⟩

theorem scale_family (hd : 0 < d) (hk : 2 ≤ k) (hs : openCube z (2*d) ⊆ V) :
    CubeFamily T m F G V 16 (2*d/k) (Finset.univ.map (tag k)) (cells T m F G z d) := by
  constructor
  · intro x
    rw [Finset.sum_map]
    exact lifted_overlap (T:=T) (m:=m) (F:=F) (G:=G) (overlap z hd (by omega : 0 < k)) x
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  exact ⟨tile z d j,Grid.center z d j,openCube_meas _ _,(inside z hd hk j).trans hs,
    Subset.rfl,open_sub_closed _ _,rfl⟩

theorem retag {X : Type*} [MeasurableSpace X] (μ : Measure X) (Q : Tags → Set X)
    (B : Set X) (ε : ℝ) (k : ℕ) :
    exceptional μ (Finset.univ.map (tag k)) Q B ε =
      exceptional μ Finset.univ (fun i => Q (tag k i)) B ε := by
  ext x
  simp only [mem_exceptional,Finset.mem_map]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,h⟩
    exact ⟨i,hi,h⟩
  rintro ⟨i,hi,h⟩
  exact ⟨_,⟨i,hi,rfl⟩,h⟩

theorem grid_cover (hd : 0 < d) (hk : 0 < k) :
    box T m F G (openCube z d) ⊆ ⋃ i : Vertex k, box T m F G (tile z d i) := by
  intro x hx
  obtain ⟨v,_,⟨_,⟨u,hu,rfl⟩,rfl⟩,rfl⟩ := mem_iUnion.mp hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover z hd hk hu)
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨v,_,⟨_,⟨u,hi,rfl⟩,rfl⟩,rfl⟩⟩

theorem neighbor (hT : T.FiniteHorizon) (he : 0 < e) (hv : Region T m F G e n V)
    (hd : 0 < d) (hk : 2 ≤ k) (hs : openCube z (2*d) ⊆ V)
    {i j : Vertex k} (ha : adj i j) :
    lower T m e * (2*d/k)^4 ≤ (sectionMass).real
      (box T m F G (tile z d i) ∩ box T m F G (tile z d j)) := by
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  have hk' : 0 < k := by omega
  obtain ⟨w,hw⟩ := common z hd hk' ha
  exact (lower_bound hT he hv (by positivity : 0 < 2*d/k)
    ((hw.trans inter_subset_left).trans ((inside z hd hk i).trans hs))).trans
      (measureReal_mono (subset_inter (sub_box (hw.trans inter_subset_left))
        (sub_box (hw.trans inter_subset_right))))

end Patch
end Flows.Billiards3D.Section.Polygon
end

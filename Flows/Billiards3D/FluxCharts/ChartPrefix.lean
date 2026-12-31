import Flows.Billiards3D.Tangencies.Prefix
import Flows.Billiards3D.FluxCharts.SheetCore
import Flows.Billiards3D.FluxCharts.ChartFluxBounds

/-! # Regular chart prefixes in arbitrary lifts and both orientations -/
open Billiard3D
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open ChartFlux
variable {T : Table} {i : Fin T.k} {F G : Frame} {y : Plane × Plane} {n : ℕ}

theorem incident_valid (h : 0 < ⟪cap G y.2,cap F y.1⟫)
    (hp : ∀ r : Bool, RegularPrefix T (incident (T:=T) (i,0) F G r y) n)
    (d : Fin 3 → ℤ) (r : Bool) :
    incident (T:=T) (i,d) F G r y ∈ T.MPos ∧
      RegularPrefix T (incident (T:=T) (i,d) F G r y) n := by
  have hm : coordAt (T:=T) (i,0) F G y ∈ T.MPos := by
    refine ⟨cap_unit G _,i,0,coord_sphere (T:=T) (i,0) F G y,?_⟩
    change 0 < ⟪cap G y.2,T.ctr i 0 + T.radius i • cap F y.1 - T.ctr i 0⟫
    rw [add_sub_cancel_left,real_inner_smul_right]
    exact mul_pos (T.radius_pos _) h
  have he (v : Fin 3 → ℤ) : incident (T:=T) (i,v) F G true y =
      T.star (coordAt (T:=T) (i,v) F G y) := by
    unfold incident
    rw [Pencil.start_past (T.radius_pos _),Table.star,
      Table.nrm_eq (coord_sphere (T:=T) (i,v) F G y),starAt]
    rfl
  have ht : incident (T:=T) (i,d) F G r y =
      tshift d (incident (T:=T) (i,0) F G r y) := by
    cases r
    · exact (tshift_coord i d F G y).symm
    · rw [he,he,← Table.star_tshift (Table.MPos_subset_M hm),tshift_coord]
  rw [ht,Table.mem_MPos_tshift,prefix_tshift]
  refine ⟨?_,hp r⟩
  cases r
  · exact hm
  rw [he]
  exact Table.star_mem_MPos hm

end Flows.Billiards3D.Section.Polygon
end

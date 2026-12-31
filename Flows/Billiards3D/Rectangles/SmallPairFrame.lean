import Flows.Billiards3D.Rectangles.SmallLipschitz

/-! # SmallPairFrame -/

open Billiard3D Set Real
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section

/-- Frames for the radius vector and the velocity.
The center is included in the position coordinate only. -/
structure PairFrame where
  q : Frame
  v : Frame
  o : E3
  r : ℝ
  pos : 0 < r

namespace PairFrame
variable (F : PairFrame)

/-- Coord. -/
def coord (x : E3 × E3) : Coordinates := (F.q.project (x.1-F.o),F.v.project x.2)
/-- Read. -/
def read (p : Coordinates) : E3 × E3 := (F.q.graph F.r p.1 + F.o,F.v.graph 1 p.2)
/-- Disks. -/
def disks := {p : Coordinates | ‖p.1‖ < F.r ∧ ‖p.2‖ < 1}
/-- Region. -/
def region := {x : E3 × E3 | F.r/2 < ⟪F.q.v,x.1-F.o⟫ ∧
    1/2 < ⟪F.v.v,x.2⟫ ∧ 0 < ⟪x.2,x.1-F.o⟫}
/-- Cap. -/
def cap := {x : E3 × E3 | x ∈ F.region ∧ ‖x.1-F.o‖ = F.r ∧ ‖x.2‖ = 1}

/-- Continuous read. -/
theorem continuous_read : Continuous F.read :=
  (((F.q.continuous_graph _).comp continuous_fst).add continuous_const).prodMk
    ((F.v.continuous_graph _).comp continuous_snd)

/-- Open disks. -/
theorem open_disks : IsOpen F.disks :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

/-- Open region. -/
theorem open_region : IsOpen F.region := by
  have h₁ : IsOpen {x : E3 × E3 | F.r/2 < ⟪F.q.v,x.1-F.o⟫} := by
    apply isOpen_lt <;> fun_prop
  have h₂ : IsOpen {x : E3 × E3 | 1/2 < ⟪F.v.v,x.2⟫} := by
    apply isOpen_lt <;> fun_prop
  have h₃ : IsOpen {x : E3 × E3 | 0 < ⟪x.2,x.1-F.o⟫} := by
    apply isOpen_lt <;> fun_prop
  exact h₁.inter (h₂.inter h₃)

/-- The graph and the two projections are inverse
to each other on the caps and the corresponding open disks. -/
theorem coord_read (p : Coordinates) : F.coord (F.read p) = p := by
  simp only [coord,read,add_sub_cancel_right,Frame.project_graph]

/-- Read coord. -/
theorem read_coord {x : E3 × E3} (hx : x ∈ F.cap) :
    F.read (F.coord x) = x ∧ F.coord x ∈ F.disks := by
  obtain ⟨⟨h₁,h₂,_⟩,ha,hb⟩ := hx
  have hq := (half_pos F.pos).trans h₁
  have hv := (half_pos zero_lt_one).trans h₂
  refine ⟨?_,F.q.interior ha hq,F.v.interior hb hv⟩
  simp only [coord,read,F.q.graph_project ha hq.le,F.v.graph_project hb hv.le,sub_add_cancel]

end PairFrame
end Flows.Billiards3D.Section

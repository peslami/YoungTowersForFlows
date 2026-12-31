import Flows.Billiards3D.Rectangles.SmallOnto

/-! # SmallData -/

open Billiard3D Billiard3D.Table Real Set Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Window
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {x y : E3 × E3} {r K : ℝ}

/-- A lifted ball about a section point, with
a specified pair of frames for its collision states. -/
structure Data (T : Table) where
  F : PairFrame
  center : E3 × E3
  radius : ℝ
  pos : 0 < radius
  small : radius ≤ 1/4
  horizon : T.FiniteHorizon
  mem : center ∈ T.Sigma (offset T)
  cover : ∀ y ∈ ball center radius ∩ T.Sigma (offset T), flow0 (-(offset T)) y ∈ F.cap
  contact : F.cap ⊆ T.M

namespace Data
variable (W : Data T)

/-- Window. -/
def window := ball W.center W.radius ∩ T.Sigma (offset T)
/-- Source. -/
def source (S : Projection T M) := ball (S.project W.center) W.radius
/-- Back. -/
def back (y : E3 × E3) := W.F.coord (flow0 (-(offset T)) y)
/-- Forward. -/
def forward (p : Coordinates) := flow0 (offset T) (W.F.read p)
/-- Target. -/
def target := W.F.disks ∩ W.F.read ⁻¹' W.F.region ∩ W.forward ⁻¹' ball W.center W.radius

/-- The forward map is continuous on the whole
coordinate plane product. The target is open. -/
theorem continuous : Continuous W.forward := by
  have h : Continuous (fun x : E3 × E3 => flow0 (offset T) x) := by
    unfold flow0
    fun_prop
  exact h.comp W.F.continuous_read

/-- Open target. -/
theorem open_target : IsOpen W.target :=
  (W.F.open_disks.inter (W.F.open_region.preimage W.F.continuous_read)).inter
    (isOpen_ball.preimage W.continuous)

/-- Forward and backward maps identify the
open target with the part of the lifted section in the ball. -/
theorem back_mem (hy : y ∈ W.window) :
    W.back y ∈ W.target ∧ W.forward (W.back y) = y := by
  have hc := W.cover y hy
  obtain ⟨he,hd⟩ := W.F.read_coord hc
  have hf : W.forward (W.back y) = y := by
    rw [forward,back,he,uncancel]
  refine ⟨⟨⟨hd,?_⟩,?_⟩,hf⟩
  · rw [mem_preimage,back,he]
    exact hc.1
  rw [mem_preimage,hf]
  exact hy.1

/-- Forward mem. -/
theorem forward_mem {p : Coordinates} (hp : p ∈ W.target) :
    W.forward p ∈ W.window ∧ W.back (W.forward p) = p := by
  have hc : W.F.read p ∈ W.F.cap := by
    refine ⟨hp.1.2,?_,W.F.v.graph_norm hp.1.1.2⟩
    rw [PairFrame.read,add_sub_cancel_right]
    exact W.F.q.graph_norm hp.1.1.1
  refine ⟨⟨hp.2,_,W.contact hc,?_⟩,?_⟩
  · exact (offset_separation W.horizon).flow_eq (offset_lt W.horizon) (W.contact hc)
  rw [back,forward,cancel,PairFrame.coord_read]

end Data

end Flows.Billiards3D.Section.Window

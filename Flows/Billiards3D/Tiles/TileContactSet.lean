import Flows.Billiards3D.Rectangles.SmallCenter
import Flows.Billiards3D.Exchange.Back
import Flows.Billiards3D.Endpoints.SectionFlux

/-! # TileContactSet -/

open Billiard3D Billiard3D.Table Real MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Window.Data
open Motion
variable {T : Table} (W : Data T) (hT : T.FiniteHorizon) {z : Orbit T}
    {s : Set (Phase T)} {x : E3 × E3}

/-- Lift the part of the projected set inside
the chart window back to the collision before the section shift. -/
def contactSet (s : Set (Phase T)) :=
  ((flow0 (Section.offset T)) ⁻¹' W.window) ∩ readPoint hT ⁻¹' s

/-- Contact meas. -/
theorem contact_meas (hs : MeasurableSet s) : MeasurableSet (W.contactSet hT s) :=
  ((continuous_flow0 _).measurable (measurableSet_ball.inter
    ((offset_separation hT).isClosed_sigma (offset_lt hT)).measurableSet)).inter
    (read_meas hT hs)

/-- Contact cap. -/
theorem contact_cap : W.contactSet hT s ⊆ W.F.cap := by
  intro x hx
  have h := W.cover _ hx.1
  rwa [cancel] at h

/-- Contact wall. -/
theorem contact_wall (hF : W.F = frames z) :
    W.contactSet hT s ⊆ T.onO (z.ball 0) := by
  intro x hx
  have h := W.contact_cap hT hx
  rw [hF] at h
  exact h.2.1

/-- The position of the lifted patch determines the
translation vector for every collision in the chosen cell. -/
theorem cell_member (hF : W.F = frames z) (hu : s ⊆ W.source (periodic hT))
    {i : Fin T.k} (hx : x ∈ T.MPos) (hi : x ∈ T.onO (i,0)) (hs : readPoint hT x ∈ s) :
    tshift (z.ball 0).2 x ∈ W.contactSet hT s := by
  have ho := (offset_separation hT).flow0_mem_sigma (offset_lt hT) (MPos_subset_M hx)
  obtain ⟨a,ha,_⟩ := onto_shift hT (periodic hT) W.mem ho (hu hs)
  have he : tshift a x ∈ W.contactSet hT s :=
    ⟨by rw [mem_preimage,flow0_tshift]; exact ha,by rw [mem_preimage,read_shift]; exact hs⟩
  have hb : tshift a x ∈ T.onO (i,a) := by
    have h := tshift_sub_ctr (T := T) a x.1 i 0
    rw [zero_add] at h
    change ‖x.1 + lattice a - T.ctr i a‖ = T.radius i
    rw [h]
    exact hi
  have eq := congrArg Prod.snd (onO_unique (W.contact_wall hT hF he) hb)
  change (z.ball 0).2 = a at eq
  rwa [eq]

end Flows.Billiards3D.Section.Window.Data

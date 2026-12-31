import Flows.Billiards3D.Tiles.TileContactMass
import Flows.Billiards3D.Tiles.TileOutgoing

/-! # TileContactImage -/

open Billiard3D Billiard3D.Table Real MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Window.Data
open Motion
variable {T : Table} (W : Data T) (hT : T.FiniteHorizon) {z : Orbit T}
    {s : Set (Phase T)} {x : E3 × E3}


/-- The preimage in the two disks is exactly
the image of the section part of the set in the chart. -/
theorem contact_image (hu : s ⊆ W.source (periodic hT)) :
    W.F.read ⁻¹' W.contactSet hT s ∩ W.F.disks =
      W.localCoord (periodic hT) '' (s ∩ surface (periodic hT)) := by
  ext p
  constructor
  · rintro ⟨hx,_⟩
    have hw : W.forward p ∈ W.window := hx.1
    refine ⟨(periodic hT).project (W.forward p),⟨hx.2,_,hw.2,rfl⟩,?_⟩
    rw [W.compute _ hw,back,forward,cancel,PairFrame.coord_read]
  rintro ⟨y,⟨hy,hz⟩,rfl⟩
  obtain ⟨x,hx,rfl⟩ := (W.bijective (periodic hT)).surjOn (show y ∈
    W.source (periodic hT) ∩ surface (periodic hT) from ⟨hu hy,hz⟩)
  rw [W.compute _ hx]
  have hf := (W.back_mem hx).2
  refine ⟨⟨?_,?_⟩,(W.back_mem hx).1.1.1⟩
  · change W.forward (W.back x) ∈ W.window
    rwa [hf]
  change (periodic hT).project (W.forward (W.back x)) ∈ s
  rwa [hf]

end Flows.Billiards3D.Section.Window.Data

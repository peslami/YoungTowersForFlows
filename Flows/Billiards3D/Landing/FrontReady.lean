import Flows.Billiards3D.Landing.FrontReduction
import Flows.Billiards3D.Landing.DiskReady

/-! # Geometric inputs to front landing -/

open Billiard3D MeasureTheory Set Real Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Motion
variable {T : Table} {P : Params} {A B L h ε U V K : ℝ}

/-- Late observations from partition and rotation.
The correlation bound used here is for volume and follows from the
qualitative mixing hypothesis on the collision map. -/
theorem Reduction.late_of_geometry (hr : Reduction T P A B)
    (ha : T.Adm P) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hb : P.νs P.a * L + T.Ccurv P.toTableConst P.b ≤ L)
    (hT : T.FiniteHorizon) (hm : T.Mixing) (hh : room P h) (hd : P.δ ≤ h/8)
    (hp : DiskPartition) (ht : ∀ C, 0 < C → DiskTilt hT P h L C) :
    ∃ C > 0, Late hT P L C := by
  obtain ⟨_,_,_,_,he,he',hu,hv,hk,hw⟩ :=
    disk_ready hT ha hh hd hL (pullBound_pos P 1).le hp ht
  exact hr.late ha hA hB hL hb hT hm hh.1.le he he' hu.le hv.le hk.le hw

end Flows.Billiards3D.Front.Rotation

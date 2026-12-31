import Flows.Billiards3D.Transport.TransportDisk

/-! # Physical conditions for one angular step -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open History Guard Angular
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3

namespace Disk
variable {D : Disk} {k : ℕ} {p : Label}

/-- Frame on an active label. -/
structure RegularAt (D : Disk) (k : ℕ) (p : Label) : Prop where
  smooth : ContDiffAt ℝ 1 (D.sectionMap k p.2) p.1
  unit : ‖(D.pos k p).2‖ = 1
  perp : ⟪D.angle k p,(D.pos k p).2⟫ = 0
  symm : ∀ v w, ⟪D.K k p v,w⟫ = ⟪v,D.K k p w⟫
  zero : D.K k p (D.pos k p).2 = 0
  positive : ∀ v, 0 ≤ ⟪v,D.K k p v⟫
  lift : ∀ w : E3, ⟪w,(D.pos k p).2⟫ = 0 →
    let f := D.sectionMap k p.2
    let v := recover (spatial f p.1) w
    spatial f p.1 v = w ∧ spin f p.1 v = D.K k p w

/-- State derivative in the moving clock. -/
theorem RegularAt.deriv (h : D.RegularAt k p) {w : E3} (hw : ⟪w,(D.pos k p).2⟫ = 0) :
    let f := D.sectionMap k p.2
    let v := recover (spatial f p.1) w
    ∃ s : ℝ, fderiv ℝ f p.1 v =
      ((w,D.K k p w),0) + s • (((D.pos k p).2,0),1) := by
  intro f v
  obtain ⟨h₁,h₂⟩ := h.lift w hw
  refine ⟨(fderiv ℝ f p.1 v).2,Prod.ext (Prod.ext ?_ ?_) ?_⟩
  · exact sub_eq_iff_eq_add.mp h₁
  · simpa only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero]
      using! h₂
  simp

end Disk
end Flows.Billiards3D.Front.Rotation.Transport

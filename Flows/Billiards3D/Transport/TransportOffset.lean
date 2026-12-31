import Flows.Billiards3D.Transport.TransportWall

/-! # First order projection to the fixed section -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x : X} {σ r t : ℝ} {initial : Bool}
    {K : Set J} {a : J} {n : E3}

namespace Wall
variable {W : Wall}

/-- Shift to first order along the flight. -/
def shift (W : Wall) (r : ℝ) (x : X) := flow0 (W.adjustment r x) x

/-- Exact values on the section. -/
theorem shift_eq (h : W.D (foot r x) = 0) : W.shift r x = x := by
  simp [shift,flow0,adjustment,h]

/-- Regularity near a transverse point. -/
theorem shift_smooth (hn : ⟪x.2,W.N (foot r x)⟫ ≠ 0) :
    ContDiffAt ℝ 1 (W.shift r) x := by
  have hf : ContDiff ℝ 1 (foot r) := by unfold foot; fun_prop
  have h : ContDiffAt ℝ 1 (W.adjustment r) x := ((W.smooth.comp hf).contDiffAt.neg).mul
    ((contDiff_snd.inner ℝ (W.normal.comp hf)).contDiffAt.inv hn)
  exact (contDiffAt_fst.add (h.smul contDiffAt_snd)).prodMk contDiffAt_snd

/-- Derivative along an arbitrary variation. -/
theorem shift_deriv (h : W.D (foot r x) = 0) (hn : ⟪x.2,W.N (foot r x)⟫ ≠ 0) (v : X) :
    fderiv ℝ (W.shift r) x v =
      (v.1+(-⟪foot r v,W.N (foot r x)⟫ * ⟪x.2,W.N (foot r x)⟫⁻¹) • x.2,v.2) := by
  have hf : ContDiff ℝ 1 (foot r) := by unfold foot; fun_prop
  have hd : DifferentiableAt ℝ (W.adjustment r) x := by
    have h' : ContDiffAt ℝ 1 (W.adjustment r) x := ((W.smooth.comp hf).contDiffAt.neg).mul
      ((contDiff_snd.inner ℝ (W.normal.comp hf)).contDiffAt.inv hn)
    exact h'.differentiableAt (by simp)
  have hi := hasFDerivAt_id (𝕜 := ℝ) x
  have hu := (hi.fst.add (hd.hasFDerivAt.smul hi.snd)).prodMk hi.snd
  rw [show fderiv ℝ (W.shift r) x = _ from hu.fderiv]
  have hz : W.adjustment r x = 0 := by simp [adjustment,h]
  simp [hz,W.adjustment_deriv h hn v]

/-- Annihilation of the free direction. -/
theorem shift_flat (h : W.D (foot r x) = 0) (hn : ⟪x.2,W.N (foot r x)⟫ ≠ 0) :
    fderiv ℝ (W.shift r) x (x.2,0) = 0 := by
  rw [shift_deriv h hn]
  unfold foot at hn
  simp [foot,neg_mul,mul_inv_cancel₀ hn]

end Wall
end Flows.Billiards3D.Front.Rotation.Transport

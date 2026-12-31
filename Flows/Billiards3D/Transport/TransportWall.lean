import Flows.Billiards3D.Transport.EndLocalPrevious
import Flows.Billiards3D.Rotation.SmoothChart
import Flows.Billiards3D.Transport.GuardVertical

/-! # Local defining functions for retained sections -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x : X} {σ r t : ℝ} {initial : Bool}
    {K : Set J} {a : J} {n : E3}

/-- Position at a fixed time before the section. -/
def foot (r : ℝ) (x : X) := x.1-r • x.2

/-- Normal and signed defining function. -/
structure Wall where
  D : E3 → ℝ
  N : E3 → E3
  smooth : ContDiff ℝ 1 D
  normal : ContDiff ℝ 1 N
  deriv : ∀ u v, fderiv ℝ D u v = ⟪v,N u⟫

namespace Wall

/-- Transverse plane. -/
def plane (n : E3) (c : ℝ) : Wall where
  D u := ⟪u,n⟫-c
  N _ := n
  smooth := (contDiff_id.inner ℝ contDiff_const).sub contDiff_const
  normal := contDiff_const
  deriv u v := by
    have h := (((hasFDerivAt_id (𝕜 := ℝ) u).inner ℝ (hasFDerivAt_const n u)).sub_const c)
    erw [h.fderiv]
    simp

/-- Sphere with unit gradient on its zero set. -/
def sphere (o : E3) (R : ℝ) : Wall where
  D u := (⟪u-o,u-o⟫-R^2)*(R⁻¹/2)
  N u := R⁻¹ • (u-o)
  smooth := (((contDiff_id.sub contDiff_const).inner ℝ
    (contDiff_id.sub contDiff_const)).sub contDiff_const).mul contDiff_const
  normal := by fun_prop
  deriv u v := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) u).sub_const o
    have hh := ((h.inner ℝ h).sub_const (R^2)).mul_const (R⁻¹/2)
    erw [hh.fderiv]
    simp [real_inner_smul_right,real_inner_comm (u-o) v]
    ring

/-- First order correction to the section time.
Only its value and first derivative on the section will be used. -/
def adjustment (W : Wall) (r : ℝ) (x : X) :=
  -(W.D (foot r x)) * ⟪x.2,W.N (foot r x)⟫⁻¹

/-- Change of position at fixed offset. -/
theorem foot_deriv (r : ℝ) (x v : X) : fderiv ℝ (foot r) x v = foot r v := by
  have h := hasFDerivAt_id (𝕜 := ℝ) x
  rw [show fderiv ℝ (foot r) x = _ from (h.fst.sub (h.snd.const_smul r)).fderiv]
  rfl

/-- Derivative of the correction on the section. -/
theorem adjustment_deriv (W : Wall) (h : W.D (foot r x) = 0)
    (hn : ⟪x.2,W.N (foot r x)⟫ ≠ 0) (v : X) :
    fderiv ℝ (W.adjustment r) x v =
      -⟪foot r v,W.N (foot r x)⟫ * ⟪x.2,W.N (foot r x)⟫⁻¹ := by
  have hf : DifferentiableAt ℝ (foot r) x := by unfold foot; fun_prop
  have hg := W.smooth.differentiable (by simp) (foot r x)
  have hc := (differentiableAt_snd.inner ℝ
    ((W.normal.differentiable (by simp) _).comp x hf)).inv hn
  change fderiv ℝ ((-(W.D ∘ foot r)) * _) x v = _
  erw [fderiv_mul (hg.comp x hf).neg hc,fderiv_neg,fderiv_comp x hg hf]
  simp [h,foot_deriv,W.deriv,mul_comm]

end Wall
end Flows.Billiards3D.Front.Rotation.Transport

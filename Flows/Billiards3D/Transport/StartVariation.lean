import Flows.Billiards3D.Rotation.SweepHeir
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # First variation of the arrival test on the transverse plane -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

local notation "J" => (E3 × E3) × ℝ
variable {F : Plane} {a z u : E2} {l s : ℝ} {τ : E2 → ℝ} {g : E2 → E2}
  {H : J → ℝ} {κ : ℝ → ℝ}

/-- State and arrival time on the transverse plane. -/
def start (F : Plane) (τ : E2 → ℝ) (g : E2 → E2) (z a u : E2) (l s : ℝ) : J :=
  ((F.Q u,velocity F g (l • a) u),time τ z (l • a) u+s)

/-- Test derivative at fixed arrival time. -/
def angularTest (H : J → ℝ) (x : J) (a : E3) :=
  fderiv ℝ H x ((0,a),0)

/-- Test derivative at fixed state. -/
def clockTest (H : J → ℝ) (x : J) := fderiv ℝ H x ((0,0),1)

/-- Derivative of the state and time at fixed foot and offset. -/
theorem start_deriv (hv : slope g (l • a) u ∈ region) :
    HasDerivAt (fun r => start F τ g z a u r s)
      ((0,vertical F g a l u),⟪a,u-z⟫) l := by
  have ht : HasDerivAt (fun r : ℝ => time τ z (r • a) u+s) ⟪a,u-z⟫ l := by
    simp only [time,real_inner_smul_left]
    simpa using ((((hasDerivAt_id' l).mul_const ⟪a,u-z⟫).const_add (τ u)).add_const s)
  exact ((hasDerivAt_const l (F.Q u)).prodMk (parameter_deriv F hv)).prodMk ht

/-- Angular and time parts of the derivative. -/
theorem test_deriv (hv : slope g (l • a) u ∈ region) (hh : ContDiff ℝ 1 H) :
    HasDerivAt (fun r => H (start F τ g z a u r s))
      (angularTest H (start F τ g z a u l s) (vertical F g a l u) +
        ⟪a,u-z⟫ * clockTest H (start F τ g z a u l s)) l := by
  have h := (hh.differentiable one_ne_zero (start F τ g z a u l s)).hasFDerivAt.comp_hasDerivAt l
    (start_deriv (F := F) (τ := τ) (z := z) (s := s) hv)
  rw [show (((0,vertical F g a l u),⟪a,u-z⟫) : J) =
    ((0,vertical F g a l u),0) + ⟪a,u-z⟫ • (((0,0),1) : J) by simp,
    map_add,map_smul,smul_eq_mul] at h
  exact h

/-- Test derivative with respect to the offset. -/
theorem offset_deriv (hh : ContDiff ℝ 1 H) :
    HasDerivAt (fun r => H (start F τ g z a u l r))
      (clockTest H (start F τ g z a u l s)) s := by
  exact (hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s (F.Q u,velocity F g (l • a) u)).prodMk
      ((hasDerivAt_id' s).const_add (time τ z (l • a) u)))

end Flows.Billiards3D.Front.Rotation

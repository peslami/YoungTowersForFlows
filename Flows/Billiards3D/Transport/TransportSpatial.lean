import Flows.Billiards3D.Transport.TransportGram

/-! # Derivatives at fixed physical time -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x : X} {σ r t : ℝ} {initial : Bool}
    {K : Set J} {a : J} {n : E3}
open ContinuousLinearMap
local notation "Frame" => E2 →L[ℝ] E3
variable {f : E2 → J} {ψ : E2 → E2} {u : E2} {A : Frame}

/-- Spatial derivative at fixed physical time. -/
def spatial (f : E2 → J) (u : E2) : Frame :=
  let D := fderiv ℝ f u
  (fst ℝ E3 E3).comp ((fst ℝ X ℝ).comp D) - ((snd ℝ X ℝ).comp D).smulRight (f u).1.2

/-- Velocity derivative. -/
def spin (f : E2 → J) (u : E2) : Frame := (snd ℝ E3 E3).comp ((fst ℝ X ℝ).comp (fderiv ℝ f u))

/-- Curvature reconstructed from the moving clock. -/
def bend (f : E2 → J) (u : E2) := (spin f u).comp (recover (spatial f u))

/-- Application of the spatial derivative. -/
theorem spatial_apply (f : E2 → J) (u v : E2) :
    spatial f u v = (fderiv ℝ f u v).1.1 - (fderiv ℝ f u v).2 • (f u).1.2 := rfl

/-- Reparametrization of a moving section. -/
theorem frame_comp (hf : DifferentiableAt ℝ f (ψ u)) (hp : DifferentiableAt ℝ ψ u) (v : E2) :
    spatial (f ∘ ψ) u v = spatial f (ψ u) (fderiv ℝ ψ u v) ∧
    spin (f ∘ ψ) u v = spin f (ψ u) (fderiv ℝ ψ u v) := by
  simp only [spatial,spin,fderiv_comp u hf hp]
  exact ⟨rfl,rfl⟩

/-- Coordinates at fixed time.
The derivative of the section time cancels from the spatial derivative. -/
theorem fixed_position (hf : DifferentiableAt ℝ f u) (s : ℝ) (v : E2) :
    fderiv ℝ (fun w => (f w).1.1 + (s-(f w).2) • (f w).1.2) u v =
      spatial f u v + (s-(f u).2) • spin f u v := by
  have h := hf.hasFDerivAt
  have hq := h.fst.fst.add ((h.snd.const_sub s).smul h.fst.snd)
  erw [hq.fderiv]
  simp [spatial_apply,spin,sub_eq_add_neg]
  abel

/-- Recovery from a left inverse killing the velocity. -/
theorem recover_unique {R : E3 →L[ℝ] E2}
    (hp : ∀ v, ⟪A v,n⟫ = 0) (hi : ∀ v, R (A v) = v)
    (hk : R n = 0) (hr : ∀ w : E3, ⟪w,n⟫ = 0 → A (R w) = w)
    (hn : ‖n‖ = 1) : recover A = R := by
  have hj : Function.Injective A := Function.LeftInverse.injective hi
  apply ContinuousLinearMap.ext
  intro w
  have hw : ⟪w-⟪w,n⟫ • n,n⟫ = 0 := by
    simp [inner_sub_left,real_inner_smul_left,hn]
  have he := congrArg (recover A) (hr _ hw)
  simpa [recover_apply hj,recover_kill hp,hk] using he.symm

end Flows.Billiards3D.Front.Rotation.Transport

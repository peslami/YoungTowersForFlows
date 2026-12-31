module

public import Flows.Anosov.Passages.PassagePositive

/-! # Absolute Jacobian of the flow -/

@[expose] public section
open Manifold Bundle
noncomputable section
namespace Flows.Anosov.Passage
open Flow
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {s t J K : ℝ} {x : M}

/-- Composition on frames.
Apply the chain rule to two consecutive spatial derivatives. -/
theorem Jacobian.add (hs : Jacobian A V s (A.act t x) J) (ht : Jacobian A V t x K) :
    Jacobian A V (s+t) x (J*K) := by
  intro v
  have he : A.act (s+t) = A.act s ∘ A.act t := (funext (A.add s t)).symm
  rw [he]
  have hd := (A.spatial s).mdifferentiable (by decide) (A.act t x)
  have hd' := (A.spatial t).mdifferentiable (by decide) x
  simp_rw [mfderiv_comp_apply x hd hd']
  exact (hs (fun i => mfderiv I₃ I₃ (A.act t) x (v i))).trans (by rw [ht v,mul_assoc])

section
open Reference
variable (h : Reference A V)

/-- Absolute Jacobian.
Choose the unique Jacobian at each point and time. -/
def Reference.jac (t : ℝ) (x : M) : ℝ := (h.exists_jacobian x t).exists.choose

/-- Frame identity.
State the defining identity on every frame. -/
theorem Reference.jac_spec (t : ℝ) (x : M) : Jacobian A V t x (h.jac t x) :=
  (h.exists_jacobian x t).exists.choose_spec

/-- Positivity.
Use invertibility at fixed time. -/
theorem Reference.jac_pos (t : ℝ) (x : M) : 0 < h.jac t x := h.positive (h.jac_spec t x)

/-- Uniqueness.
Identify every candidate satisfying the defining relation. -/
theorem Reference.jac_eq (hj : Jacobian A V t x J) : h.jac t x = J :=
  (h.exists_jacobian x t).unique (h.jac_spec t x) hj

/-- Cocycle identity.
Compose the two Jacobians at the appropriate base points. -/
theorem Reference.jac_add (s t : ℝ) (x : M) :
    h.jac (s+t) x = h.jac s (A.act t x) * h.jac t x :=
  h.jac_eq ((h.jac_spec s (A.act t x)).add (h.jac_spec t x))

/-- Initial value.
Evaluate the derivative of the identity map. -/
theorem Reference.jac_zero (x : M) : h.jac 0 x = 1 := by
  apply h.jac_eq
  intro v
  rw [show A.act 0 = id from funext A.zero,mfderiv_id,one_mul]
  rfl

end
end Flows.Anosov.Passage

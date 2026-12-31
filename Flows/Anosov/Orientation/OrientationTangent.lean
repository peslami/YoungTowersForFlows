module

public import Flows.Anosov.Orientation.OrientationConnected

/-! # Tangent spaces on the orientation cover -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Orientation.Sheet
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M]

/-- Smooth projection.
Use the identity in the chosen coordinates. -/
theorem regular_base {n : ℕ∞ω} : ContMDiff I₃ I₃ n (base : Sheet M → M) := by
  intro x
  exact contMDiffAt_iff.mpr ⟨projection.continuous.continuousAt,
    (contMDiffAt_iff.mp (contMDiffAt_id (I := I₃) (n := n) (x := x.base))).2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Differential of the projection.
Identify tangent vectors in the chosen charts. -/
theorem derivative (x : Sheet M) (v : TangentSpace I₃ x) :
    mfderiv I₃ I₃ base x v = (show TangentSpace I₃ x.base from v) := by
  have h := (regular_base (n := 1)).mdifferentiable one_ne_zero x
  have he := congrArg (fun p : TangentSpace I₃ x.base →L[ℝ] TangentSpace I₃ x.base =>
    p v) (mfderiv_id (I := I₃) (x := x.base))
  rw [mfderiv,ite_eq_left mdifferentiableAt_id] at he
  rw [mfderiv,ite_eq_left h]
  exact he

variable [g : RiemannianBundle (fun x : M => TangentSpace I₃ x)]

/-- Lifted inner product.
Use the inner product of the projected vectors. -/
instance tangent : RiemannianBundle (fun x : Sheet M => TangentSpace I₃ x) where
  g :=
    { inner := fun x => g.g.inner x.base
      symm := fun x => g.g.symm x.base
      pos := fun x => g.g.pos x.base
      continuousAt := fun x => g.g.continuousAt x.base
      isVonNBounded := fun x => g.g.isVonNBounded x.base }

end Flows.Anosov.Orientation.Sheet

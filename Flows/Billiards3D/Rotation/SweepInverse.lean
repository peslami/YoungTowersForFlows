import Flows.Billiards3D.Rotation.SweepTube
import Flows.Billiards3D.Rotation.RotationTilt

/-! # Inverse coordinates of the tilted line family -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
variable (F : Plane)


/-- Signed distance from the transverse section along the line. -/
def signed (q p : E3) := ⟪q-F.q,F.N⟫ / ⟪p,F.N⟫

/-- Foot of the line in the transverse plane. -/
def foot (q p : E3) := dir F (q-F.q-signed F q p • p)

/-- Invert the line map on the open disk. -/
theorem invert {v : E2} (hv : v ∈ ball (0:E2) 1) (u : E2) (s : ℝ) :
    let p := lift F v
    let q := F.Q u+s • p
    signed F q p = s ∧ foot F q p = u := by
  have hn : 0 < ⟪lift F v,F.N⟫ := by
    rw [lift,inner_add_left,F.perp,real_inner_smul_left,real_inner_self_eq_norm_sq,F.unit,
      altitude,real_inner_self_eq_norm_sq]
    rw [mem_ball,dist_zero_right] at hv
    have : 0 < 1 - ‖v‖^2 := by nlinarith [norm_nonneg v]
    simpa using Real.sqrt_pos.2 this
  have he : signed F (F.Q u+s • lift F v) (lift F v) = s := by
    rw [signed,Plane.Q,add_assoc,add_sub_cancel_left,inner_add_left,F.perp,
      real_inner_smul_left,zero_add,mul_div_cancel_right₀ _ hn.ne']
  refine ⟨he,?_⟩
  dsimp only [foot]
  rw [he,Plane.Q,add_assoc,add_sub_cancel_left,add_sub_cancel_right]
  apply ext_inner_right ℝ
  intro w
  rw [dir,ContinuousLinearMap.adjoint_inner_left]
  exact F.E.inner_map_map u w

/-- Density expressed in the inverse coordinates. -/
def density (τ : E2 → ℝ) (g : E2 → E2) (z : E2)
    (k : E2 → E2 → ℝ → ℝ≥0∞) (q p : E3) :=
  let u := foot F q p
  let a := dir F p-g u
  k u a (-signed F q p-time τ z a u)

/-- Measurability of the density. -/
theorem density_measurable {τ : E2 → ℝ} {g : E2 → E2} (z : E2)
    {k : E2 → E2 → ℝ → ℝ≥0∞} (ht : Measurable τ) (hg : Measurable g)
    (hk : Measurable (fun x : E2 × E2 × ℝ => k x.1 x.2.1 x.2.2)) :
    Measurable (Function.uncurry (density F τ g z k)) := by
  let a := fun x : E3 × E3 => dir F x.2-g (foot F x.1 x.2)
  exact hk.comp (show Measurable (fun x : E3 × E3 =>
    (foot F x.1 x.2,a x,-signed F x.1 x.2-time τ z (a x) (foot F x.1 x.2))) from by
      unfold a time foot signed; fun_prop)

end Flows.Billiards3D.Front.Rotation

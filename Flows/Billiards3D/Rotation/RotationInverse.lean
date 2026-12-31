import Flows.Billiards3D.Rotation.RotationArrival

/-! # An expanding chart on the advanced tangent plane -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h : ℝ}

/-- Domain on the arrival plane. -/
def domain (F : Plane) (ℓ : StdPair) := project F ℓ '' ℓ.D

/-- Original coordinates of a plane ray. -/
def inv (F : Plane) (ℓ : StdPair) := Function.invFunOn (project F ℓ) ℓ.D

/-- Velocity as a function of plane coordinates. -/
def ray (F : Plane) (ℓ : StdPair) (u : E2) := ℓ.vel (inv F ℓ u)

/-- Arrival counted from the advanced front. -/
def delay (F : Plane) (ℓ : StdPair) (h : ℝ) (u : E2) := arrival F ℓ (inv F ℓ u)-h

/-- Direction projected onto the plane. -/
def grad (F : Plane) (ℓ : StdPair) (u : E2) := dir F (ray F ℓ u)

/-- Recovery of the plane coordinate. -/
theorem inv_mem (hu : u ∈ domain F ℓ) :
    inv F ℓ u ∈ ℓ.D ∧ project F ℓ (inv F ℓ u) = u := Function.invFunOn_pos hu

namespace Centered
variable (a : Centered P ℓ F h)
include a

/-- The position cannot contract on forward projection.
Use the two signs of the secant cone separately, since the two
arrival times can differ. -/
theorem expand (hu : u ∈ ℓ.D) (hv : v ∈ ℓ.D) :
    ‖ℓ.pos v-ℓ.pos u‖ ≤ ‖project F ℓ v-project F ℓ u‖ := by
  have hs := (abs_fl_le_fm_iff _ _).mp (a.graph.cone.1 _ (mem_image_of_mem _ hu) _
    (mem_image_of_mem _ hv))
  have h₁ : ⟪ℓ.pos v-ℓ.pos u,ℓ.vel u⟫ ≤ 0 := hs.1
  have h₂ : 0 ≤ ⟪ℓ.pos v-ℓ.pos u,ℓ.vel v⟫ := hs.2
  let X := ℓ.pos v-ℓ.pos u
  let V := arrival F ℓ v • ℓ.vel v-arrival F ℓ u • ℓ.vel u
  have h₃ : 0 ≤ ⟪X,V⟫ := by
    unfold V
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (a.flight hu).1.le h₁).trans
      (mul_nonneg (a.flight hv).1.le h₂))
  have he : F.E (project F ℓ v-project F ℓ u) = X+V := by
    rw [show F.E (project F ℓ v-project F ℓ u) =
      F.Q (project F ℓ v)-F.Q (project F ℓ u) by simp [Plane.Q],
      a.point_eq hv,a.point_eq hu,point,point,add_sub_add_comm]
  rw [← F.E.norm_map,he]
  change ‖X‖ ≤ ‖X+V‖
  nlinarith [norm_add_sq_real X V,norm_nonneg (X+V),sq_nonneg ‖V‖]

/-- Inverse coordinates. -/
theorem inverse :
    InjOn (project F ℓ) ℓ.D ∧ IsOpen (domain F ℓ) ∧
    ∀ u ∈ domain F ℓ, ContDiffAt ℝ 1 (inv F ℓ) u := by
  apply inverse_of_expanding a.graph.isOpen (fun _ hu => (a.smooth hu).2) zero_lt_one
  intro u hu v hv
  rw [one_mul]
  exact (ℓ.norm_sub_le_norm_pos_sub u v).trans (a.expand hu hv)

/-- Recovery of the original coordinate. -/
theorem left (hu : u ∈ ℓ.D) : inv F ℓ (project F ℓ u) = u := by
  obtain ⟨h₁,h₂⟩ := inv_mem (mem_image_of_mem (project F ℓ) hu)
  exact a.inverse.1 h₁ hu h₂

/-- Regularity on the open plane domain. -/
theorem smooth_plane (hu : u ∈ domain F ℓ) :
    ContDiffAt ℝ 1 (ray F ℓ) u ∧ ContDiffAt ℝ 1 (delay F ℓ h) u ∧
      ContDiffAt ℝ 1 (grad F ℓ) u := by
  have hx := (inv_mem hu).1
  have hi := a.inverse.2.2 u hu
  have hp : ContDiffAt ℝ 1 (ray F ℓ) u :=
    (StdGraph.contDiffAt_phase (a.graph.contDiffAt_of_mem hx)).snd.comp u hi
  exact ⟨hp,((a.smooth hx).1.comp u hi).sub contDiffAt_const,(dir F).contDiff.contDiffAt.comp u hp⟩

end Centered

end Flows.Billiards3D.Front.Rotation

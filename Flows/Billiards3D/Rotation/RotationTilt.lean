import Flows.Billiards3D.Rotation.RotationPlane

/-! # Linear changes of arrival time and the rotated front -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {F : Plane} {g : E2 → E2} {τ : E2 → ℝ} {u a z : E2} {l : ℝ}

/-- Time. -/
def time (τ : E2 → ℝ) (z a u : E2) := τ u + ⟪a,u-z⟫
/-- Slope. -/
def slope (g : E2 → E2) (a u : E2) := g u + a
/-- Velocity. -/
def velocity (F : Plane) (g : E2 → E2) (a u : E2) := lift F (slope g a u)
/-- Front. -/
def front (F : Plane) (τ : E2 → ℝ) (g : E2 → E2) (z a u : E2) :=
  F.Q u - time τ z a u • velocity F g a u
/-- Vertical. -/
def vertical (F : Plane) (g : E2 → E2) (a : E2) (l : ℝ) (u : E2) :=
  F.E a + fderiv ℝ altitude (slope g (l • a) u) a • F.N

/-- Time deriv. -/
theorem time_deriv (ht : HasFDerivAt τ (innerSL ℝ (g u)) u) (z a : E2) :
    HasFDerivAt (time τ z a) (innerSL ℝ (slope g a u)) u := by
  rw [slope,map_add]
  rw [show time τ z a = τ + fun x => ⟪a,x⟫ - ⟪a,z⟫ by ext; simp [time,inner_sub_right]]
  exact ht.add ((innerSL ℝ a).hasFDerivAt.sub_const ⟪a,z⟫)

/-- Same hessian. -/
theorem same_hessian (hg : DifferentiableAt ℝ g u) (a : E2) :
    HasFDerivAt (slope g a) (fderiv ℝ g u) u :=
  hg.hasFDerivAt.add_const a

/-- Parameter deriv. -/
theorem parameter_deriv (F : Plane) (hv : slope g (l • a) u ∈ region) :
    HasDerivAt (fun j : ℝ => velocity F g (j • a) u) (vertical F g a l u) l := by
  have h : HasDerivAt (fun j : ℝ => slope g (j • a) u) a l := by
    simpa [slope] using ((hasDerivAt_id' l).smul_const a).const_add (g u)
  exact (lift_deriv F hv).comp_hasDerivAt l h

/-- Initial. -/
theorem initial {p q : E3} (hp : ‖p‖ = 1) (ha : 0 ≤ ⟪p,F.N⟫)
    (hg : g u = dir F p) (ht : F.Q u = q + τ u • p) (z : E2) :
    velocity F g 0 u = p ∧ front F τ g z 0 u = q := by
  have he : velocity F g 0 u = p := by
    rw [velocity,slope,add_zero,hg,lift_project F hp ha]
  exact ⟨he,by rw [front,he,time,inner_zero_left,add_zero,ht,add_sub_cancel_right]⟩

/-- Inside. -/
theorem inside (hg : ‖g u‖ ≤ 1/2) (ha : ‖a‖ ≤ 1/4) : slope g a u ∈ region := by
  rw [region,mem_closedBall,dist_zero_right,slope]
  exact (norm_add_le _ _).trans (by linarith)

/-- Velocity gap. -/
theorem velocity_gap (F : Plane) (hg : ‖g u‖ ≤ 1/2) (ha : ‖a‖ ≤ 1/4) :
    ‖velocity F g a u-velocity F g 0 u‖ ≤ 3*‖a‖ := by
  obtain ⟨hu,hv⟩ := unit F (inside hg ha)
  obtain ⟨hx,hy⟩ := unit F (inside (a := 0) hg (by norm_num))
  simpa only [velocity,project_lift,slope,add_zero,add_sub_cancel_left] using
    direction_inverse F hu hx hv hy

/-- Unit perp. -/
theorem unit_perp {f : E2 → E3} (hf : DifferentiableAt ℝ f u)
    (he : ∀ᶠ x in 𝓝 u, ‖f x‖ = 1) (v : E2) : ⟪fderiv ℝ f u v,f u⟫ = 0 := by
  have ha := hf.hasFDerivAt.inner ℝ hf.hasFDerivAt
  have h1 : (fun x => ⟪f x,f x⟫) =ᶠ[𝓝 u] fun _ => (1:ℝ) := he.mono fun x hx => by
    simp [hx]
  have h2 := DFunLike.congr_fun (ha.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq h1)) v
  change ⟪f u,fderiv ℝ f u v⟫ + ⟪fderiv ℝ f u v,f u⟫ = 0 at h2
  rw [real_inner_comm] at h2
  linarith

/-- Front deriv. -/
theorem front_deriv (ht : HasFDerivAt τ (innerSL ℝ (g u)) u) (hg : DifferentiableAt ℝ g u)
    (hv : ∀ᶠ x in 𝓝 u, slope g a x ∈ region) (z : E2) (w : E2) :
    let p := velocity F g a
    let X := front F τ g z a
    DifferentiableAt ℝ X u ∧ ⟪fderiv ℝ X u w,p u⟫ = 0 := by
  intro p X
  have hp : DifferentiableAt ℝ p u :=
    (lift_deriv F hv.self_of_nhds).differentiableAt.comp u (same_hessian hg a).differentiableAt
  have hd : HasFDerivAt F.Q F.E.toContinuousLinearMap u :=
    F.E.toContinuousLinearMap.hasFDerivAt.const_add F.q
  have hf := hd.sub ((time_deriv ht z a).smul hp.hasFDerivAt)
  refine ⟨hf.differentiableAt,?_⟩
  have he : ∀ᶠ x in 𝓝 u, ‖p x‖ = 1 := hv.mono fun _ hx => (unit F hx).1
  have eq : ⟪F.E w,p u⟫ = ⟪slope g a u,w⟫ := by
    rw [real_inner_comm,← project_lift F (slope g a u),dir,
      ContinuousLinearMap.adjoint_inner_left]
    rfl
  change ⟪fderiv ℝ (F.Q - time τ z a • p) u w,p u⟫ = 0
  rw [hf.fderiv]
  change ⟪F.E w - (time τ z a u • fderiv ℝ p u w +
    ⟪slope g a u,w⟫ • p u),p u⟫ = 0
  rw [inner_sub_left,eq,inner_add_left,real_inner_smul_left,unit_perp hp he,
    real_inner_smul_left,real_inner_self_eq_norm_sq,he.self_of_nhds]
  ring
end Flows.Billiards3D.Front.Rotation

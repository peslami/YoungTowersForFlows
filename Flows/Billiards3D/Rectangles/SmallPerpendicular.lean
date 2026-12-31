import Flows.Billiards3D.Rectangles.SmallCompressed

/-! # SmallPerpendicular -/

open Billiard3D Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Curvature
variable {T : Table} {C H L : ℝ} {d : Control T}

namespace Curvature

/-- Limit perp. -/
theorem limit_perp {f : ℕ → Op} {U : Op} {v x : E3} (h : Tendsto f atTop (𝓝 U))
    (hf : ∀ n, Form (f n)) (ha : ∀ n, Axis (f n) v) (hx : ⟪v,x⟫ = 0) :
    ⟪v,U x⟫ = 0 := by
  have hc : Continuous (fun X : Op => ⟪v,X x⟫) :=
    continuous_const.inner (continuous_id.clm_apply continuous_const)
  exact tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto _).comp h) tendsto_const_nhds
    (Eventually.of_forall fun n => (ha n).perp (hf n) hx)

/-- Both limiting operators preserve the plane
perpendicular to the velocity at the current collision. -/
theorem transverse_limits (d : Control T) (z : Orbit T) {x : E3} (hx : ⟪z.v 0,x⟫ = 0) :
    ⟪z.v 0,unstable z 0 x⟫ = 0 ∧ ⟪z.v 0,stable z 0 x⟫ = 0 := by
  refine ⟨limit_perp (tendsto_unstable d z 0) (out_form z 0) (out_axis z 0) hx,?_⟩
  have hv : z.rev.v (-1) = -z.v 0 := by rw [z.v_rev]; norm_num
  have hw : ⟪z.rev.v (-1),x⟫ = 0 := by rw [hv,inner_neg_left,hx,neg_zero]
  have ha (n : ℕ) : Axis (K z.rev (-0) n) (z.rev.v (-1)) := by
    simpa using K_axis z.rev (-1) n
  have ht := limit_perp (tendsto_before d z.rev (-0)) (K_form _ _) ha hw
  rw [hv,inner_neg_left] at ht
  rw [stable,neg_apply,inner_neg_right]
  exact ht

end Curvature

end Flows.Billiards3D.Section

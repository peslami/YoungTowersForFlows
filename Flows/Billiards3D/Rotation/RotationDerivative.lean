import Flows.Billiards3D.Rotation.RotationParametric
import Flows.Billiards3D.Fronts.FrontCurvature

/-! # The curvature operator in an arbitrary front parametrization -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

namespace Surface

variable {P : Params} {q p : E2 → E3} {z u v y : E2} {d L r : ℝ}
  {O : E3 ≃ₗᵢ[ℝ] E3} (a : Surface P q p z d L) (ho : O e3 = p z)
include a ho

/-- Inverse on the original disk. -/
theorem back (hu : u ∈ ball z d) : backCoord O q z d (coord O q z u) = u := by
  obtain ⟨hy,he⟩ := back_mem (mem_image_of_mem (coord O q z) hu)
  exact (a.inverse ho).1 hy hu he

/-- Chain rule along the parametrized front. -/
theorem curvature_eq (r : ℝ) (hu : u ∈ ball z d) (v : E2) :
    (graph O q z d r).B (coord O q z u) (fderiv ℝ q u v) = fderiv ℝ p u v := by
  let W := graph O q z d r
  let c := coord O q z
  have h : W.phase ∘ c =ᶠ[𝓝 u] fun x => (q x,p x) := by
    filter_upwards [isOpen_ball.mem_nhds hu] with x hx
    exact (a.chart_phase ho (mem_image_of_mem _ hx)).trans (by rw [a.back ho hx])
  have he := a.chart_two (r := r) ho (mem_image_of_mem _ hu)
  have hd := ((a.chart_smooth (O:=O) hu).differentiableAt one_ne_zero).hasFDerivAt
  have hp := (StdGraph.hasFDerivAt_vel he).comp u hd
  have hq := (StdGraph.hasFDerivAt_pos he).comp u hd
  have hv : p =ᶠ[𝓝 u] W.vel ∘ c := h.symm.mono fun _ hx => congrArg Prod.snd hx
  have hx : q =ᶠ[𝓝 u] W.pos ∘ c := h.symm.mono fun _ hx => congrArg Prod.fst hx
  rw [(hp.congr_of_eventuallyEq hv).fderiv,(hq.congr_of_eventuallyEq hx).fderiv]
  exact W.B_dpos _ _

/-- Tangent preimage with a uniform norm bound. -/
theorem preimage (r : ℝ) (hy : y ∈ coord O q z '' ball z d) (w : E3) :
    let u := backCoord O q z d y
    ∃ v : E2, fderiv ℝ q u v = perp ((graph O q z d r).vel y) w ∧ ‖v‖ ≤ L⁻¹*‖w‖ := by
  intro u
  let W := graph O q z d r
  let Y := backCoord O q z d
  have hu := (back_mem hy).1
  have eq : W.pos =ᶠ[𝓝 y] q ∘ Y :=
    ((a.inverse ho).2.1.eventually_mem hy).mono fun _ hx => graph_pos hx
  have hd := (((a.smooth _ hu).1.differentiableAt one_ne_zero).hasFDerivAt.comp y
    (((a.inverse ho).2.2 y hy).differentiableAt one_ne_zero).hasFDerivAt)
  have he := (StdGraph.hasFDerivAt_pos (a.chart_two (r:=r) ho hy)).unique
    (hd.congr_of_eventuallyEq eq)
  let v := projE (W.rot.symm (perp (W.vel y) w))
  have hx : fderiv ℝ q u (fderiv ℝ Y y v) = perp (W.vel y) w :=
    (DFunLike.congr_fun he.symm v).trans (StdGraph.dpos_projE
      (inner_perp_left_self (W.norm_vel y) w))
  refine ⟨_,hx,?_⟩
  rw [le_inv_mul_iff₀ a.lower]
  have hb := le_norm_fderiv ((a.smooth u hu).1.differentiableAt one_ne_zero).hasFDerivAt
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) (a.expand _ hu)) (fderiv ℝ Y y v)
  rw [hx] at hb
  exact hb.trans (norm_perp_le (W.norm_vel y) w)

end Surface

end Flows.Billiards3D.Front.Rotation

import Flows.Billiards3D.Transport.WeakTests

/-! # The weak divergence formula after change of variables -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
variable {U : Set E2} {ψ : E2 → E2} {x : E2} {f : E2 → ℝ}
variable {Y W : E2 → E2}

/-- Transport of the directional derivative.
The direction on the original plane is the differential of the
coordinate map applied to the direction on the descendant. -/
theorem Change.derivative (h : Change U ψ) (hx : x ∈ U) {g : E2 → ℝ}
    (hg : ContDiff ℝ 1 g) (he : ∀ x ∈ U, g (ψ x) = f x)
    (hw : Y (ψ x) = fderiv ℝ ψ x (W x)) :
    fderiv ℝ g (ψ x) (Y (ψ x)) = fderiv ℝ f x (W x) := by
  have hh : g ∘ ψ =ᶠ[𝓝 x] f :=
    by filter_upwards [h.domain.mem_nhds hx] with y hy using he y hy
  rw [hw,← hh.fderiv_eq,fderiv_comp _ (hg.differentiable one_ne_zero _)
    ((h.smooth x hx).differentiableAt one_ne_zero)]
  rfl

/-- Testing the pulled back divergence. -/
theorem Change.test_pull (h : Change U ψ)
    (hw : ∀ x ∈ U, Y (ψ x) = fderiv ℝ ψ x (W x))
    {g : E2 → ℝ} (hg : ContDiff ℝ 1 g) (he : ∀ x ∈ U, g (ψ x) = f x)
    (hi : (∫ y in ψ '' U, g y * divergence Y y) =
      -∫ y in ψ '' U, fderiv ℝ g y (Y y)) :
    (∫ x in U, f x * (divergence Y (ψ x) * jac ψ x)) =
      -∫ x in U, fderiv ℝ f x (jac ψ x • W x) := by
  have hc (k : E2 → ℝ) := integral_image_eq_integral_abs_det_fderiv_smul volume
    h.domain.measurableSet (fun y hy =>
      (h.smooth y hy).differentiableAt one_ne_zero |>.hasFDerivAt.hasFDerivWithinAt) h.injective k
  rw [hc,hc] at hi
  refine Eq.trans ?_ (hi.trans (congrArg Neg.neg ?_))
  · refine setIntegral_congr_fun h.domain.measurableSet fun x hx => ?_
    simp only [he x hx,jac,smul_eq_mul]
    ring
  refine setIntegral_congr_fun h.domain.measurableSet fun x hx => ?_
  rw [h.derivative hx hg he (hw x hx),map_smul]
  rfl

end Flows.Billiards3D.Front.Rotation

import Flows.Billiards3D.TangentDirections.RadialJac
import Flows.Billiards3D.TangentDirections.FluxRelative

/-! # Exact rescaled mass of a restricted line test -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

namespace Radial
variable {p x : E3} {r : ℝ}

def domain : Set (X) := {z | z.2 ∈ source z.1}
theorem domain_meas : MeasurableSet domain := by
  unfold domain source
  simp only [ofPred_and,perpOp_apply]
  exact (measurableSet_lt (by fun_prop) measurable_const).inter
    ((measurableSet_lt measurable_const (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) measurable_const))

def base : Measure (X) := (Billiard3D.area.prod volume).restrict domain

theorem bounded (hp : ‖p‖ = 1) (hx : x ∈ source p) : ‖x‖ < 2 := by
  have h : ‖perpOp p x‖ < 1 := by nlinarith [hx.2.2]
  have hi := hx.1
  have he : x = perpOp p x + ⟪p,x⟫ • p := by rw [perpOp_apply,sub_add_cancel]
  refine (congrArg norm he).le.trans_lt ((norm_add_le _ _).trans_lt ?_)
  rw [norm_smul,Real.norm_eq_abs,hp]
  linarith

instance : IsFiniteMeasure base where
  measure_univ_lt_top := by
    rw [base,Measure.restrict_apply_univ,Measure.prod_apply domain_meas]
    have he : (∫⁻ p, volume (Prod.mk p ⁻¹' domain) ∂Billiard3D.area) ≤
        ∫⁻ _p, volume (Metric.ball (0:E3) 2) ∂Billiard3D.area := by
      refine lintegral_mono_ae (ae_area.mono fun p hp => measure_mono fun x hx => ?_)
      simpa using bounded hp (show x ∈ source p from hx)
    exact he.trans_lt (by rw [lintegral_const]; exact ENNReal.mul_lt_top measure_ball_lt_top (measure_lt_top _ _))

def line (b : Label T) (s : ℝ) (z : X) :=
  (stretch z.1 (T.radius b.1) s z.2 + perpOp z.1 (T.ctr b.1 b.2), z.1)

theorem line_meas (b : Label T) (s : ℝ) : Measurable (line b s) := by
  unfold line stretch factor
  simp only [perpOp_apply]
  fun_prop

set_option maxHeartbeats 800000 in
theorem formula (hp : ‖p‖ = 1) (hs : 0 < s) (hr : s < r^2) (g : E3 → ℝ≥0∞) :
    ∫⁻ y in shell p r s, g y ∂volume =
      ENNReal.ofReal (2*s) * ∫⁻ x in source p, g (stretch p r s x) ∂volume := by
  have hm : MeasurableSet (source p) :=
    by
      unfold source
      simp only [ofPred_and,perpOp_apply]
      exact (measurableSet_lt (by fun_prop) measurable_const).inter
        ((measurableSet_lt measurable_const (by fun_prop)).inter
          (measurableSet_lt (by fun_prop) measurable_const))
  have hder (x : E3) (hx : x ∈ source p) := radial_deriv hp hs hr hx
  rw [← image_shell hp hs hr,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul (f' := fderiv ℝ (stretch p r s)) volume hm
      (fun x hx => (hder x hx).choose_spec.1.differentiableAt.hasFDerivAt.hasFDerivWithinAt)
      (injective hp hs hr),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hm fun x hx => ?_
  obtain ⟨L,hL,hdet⟩ := hder x hx
  rw [hL.fderiv,hdet,abs_of_pos (by positivity : 0 < 2*s)]

set_option maxHeartbeats 800000 in
theorem rescaled (hT : T.FiniteHorizon) (i : Fin T.k) (b : Label T)
    (hs : 0 < s) (hr : s < T.radius b.1 ^ 2) {U : Set (X)} (hU : MeasurableSet U) :
    lineMeasure (testedLines T i b s U) =
      ENNReal.ofReal (2*s) * base (line b s ⁻¹' testedLines T i b s U) := by
  have hm := (testedLines_meas hT i b s hU).preimage (line_meas b s)
  rw [tested_relative hT i b s hU,base,Measure.restrict_apply hm,
    Measure.prod_apply (hm.inter domain_meas),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (ae_area.mono fun p hp => ?_)
  dsimp only
  rw [formula hp hs hr (fun v => (testedLines T i b s U).indicator (1 : X → ℝ≥0∞) (v + perpOp p (T.ctr b.1 b.2),p))]
  congr 1
  have he : MeasurableSet (source p) :=
    by
      unfold source
      simp only [ofPred_and,perpOp_apply]
      exact (measurableSet_lt (by fun_prop) measurable_const).inter
        ((measurableSet_lt measurable_const (by fun_prop)).inter
          (measurableSet_lt (by fun_prop) measurable_const))
  have hm' : MeasurableSet (Prod.mk p ⁻¹' (line b s ⁻¹' testedLines T i b s U ∩ domain)) := (hm.inter domain_meas).preimage (measurable_const.prodMk measurable_id)
  rw [← lintegral_indicator he,← lintegral_indicator_one hm']
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ source p <;> by_cases hy : line b s (p,x) ∈ testedLines T i b s U <;>
    simp only [line] at hy <;> simp only [indicator,domain,hx,hy,line,mem_preimage,mem_inter_iff,mem_ofPred_eq,ite_false,ite_true,and_true,and_false,Pi.one_apply]
end Radial
end Flows.Billiards3D.Section.Polygon
end

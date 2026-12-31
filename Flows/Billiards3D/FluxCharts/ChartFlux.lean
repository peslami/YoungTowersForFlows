import Flows.Billiards3D.FluxCharts.PencilChart
import Flows.Billiards3D.Tiles.TileCylinder

/-! # Plane coordinates for the two spherical factors -/
open Billiard3D Real MeasureTheory Set Metric
open scoped Topology ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace ChartFlux
variable (F G : Frame) {c : E3} {r : ℝ} {y : Plane}

def cap (F : Frame) (y : Plane) := Pencil.chart F.v (F.lift y)

def pair (F G : Frame) (c : E3) (r : ℝ) (u : Plane × Plane) :=
  (c + r • cap F u.1, cap G u.2)

theorem coord (y : Plane) : F.axialMap (y,1) = F.v + F.lift y := by
  change F.lift y + (1:ℝ) • F.v = _
  rw [one_smul,add_comm]

theorem len (y : Plane) : 1 ≤ ‖F.v + F.lift y‖ := by
  have h := real_inner_le_norm F.v (F.v + F.lift y)
  rwa [inner_add_right,F.normal,real_inner_self_eq_norm_sq,F.unit,one_pow,add_zero,one_mul] at h

theorem cap_unit (y : Plane) : ‖cap F y‖ = 1 :=
  Curvature.direct_norm (norm_pos_iff.mp (zero_lt_one.trans_le (len F y)))

theorem cap_meas : Measurable (cap F) := by
  have hc : Continuous F.lift := F.lift.continuous_of_finiteDimensional
  unfold cap Pencil.chart Curvature.direct
  fun_prop

theorem cap_inj : Function.Injective (cap F) := by
  intro x y he
  have aux (x : Plane) : F.axialMap.symm (cap F x) = ‖F.v+F.lift x‖⁻¹ • (x,(1:ℝ)) := by
    change F.axialMap.symm (‖F.v + F.lift x‖⁻¹ • (F.v + F.lift x)) = _
    rw [map_smul,← coord F,ContinuousLinearEquiv.symm_apply_apply]
  have h := congrArg F.axialMap.symm he
  rw [aux,aux] at h
  have he' := congrArg Prod.snd h
  simp only [Prod.smul_snd,smul_eq_mul,mul_one] at he'
  rw [he'] at h
  exact congrArg Prod.fst (smul_right_injective _ (inv_ne_zero
    (ne_of_gt (zero_lt_one.trans_le (len F y)))) h)

theorem cap_emb : MeasurableEmbedding (cap F) :=
  (cap_meas F).measurableEmbedding (cap_inj F)

theorem pair_emb (hr : 0 < r) : MeasurableEmbedding (pair F G c r) := by
  have hm : Measurable (pair F G c r) :=
    ((measurable_const (a := c)).add ((measurable_const (a := r)).smul ((cap_meas F).comp measurable_fst))).prodMk
      ((cap_meas G).comp measurable_snd)
  apply hm.measurableEmbedding
  intro u v h
  exact Prod.ext (cap_inj F (smul_right_injective _ hr.ne'
    (add_left_cancel (congrArg Prod.fst h)))) (cap_inj G (congrArg Prod.snd h))

/-- Euclidean axial normalization, following Rotation.SweepFrame.axial. -/
theorem axial : F.axialVolume = volume := by
  let e : WithLp 2 (Plane × ℝ) ≃ₗᵢ[ℝ] E3 :=
    { toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Plane × ℝ)).trans F.axialMap.toLinearEquiv
      norm_map' := by
        intro x
        change ‖F.lift x.fst + x.snd • F.v‖ = ‖x‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [WithLp.prod_norm_sq_eq_of_L2,← real_inner_self_eq_norm_sq,inner_add_left,
            inner_add_right,inner_add_right,real_inner_smul_left,real_inner_smul_left,
            real_inner_smul_right,real_inner_smul_right,F.normal,real_inner_comm F.v (F.lift x.fst),F.normal,
            real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,F.lift_norm,F.unit,Real.norm_eq_abs,
            sq_abs]
        ring }
  exact (e.measurePreserving.comp (WithLp.volume_preserving_toLp Plane ℝ)).map_eq

end ChartFlux
end Flows.Billiards3D.Section.Polygon
end

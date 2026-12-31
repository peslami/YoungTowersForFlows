import Flows.Billiards3D.Flow.MotionBalance

/-! # MotionInvariant -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Motion

variable {T : Table} {x y : E3 × E3} {s t : ℝ}


open Volume
local notation "X" => E3 × E3

open scoped ENNReal
variable (hT : T.FiniteHorizon)

variable {f : Phase T → ℝ≥0∞}

/-- Arc finite. -/
theorem arc_finite (hb : ∀ p, f p ≤ 1) (t : ℝ) :
    (∫⁻ x, arc hT f x t ∂T.mu) ≠ ⊤ := by
  have := section_finite hT
  have h (x : X) : arc hT f x t ≤ ENNReal.ofReal t := by
    refine (lintegral_mono (g := fun _ => (1:ℝ≥0∞)) (fun r => hb _)).trans_eq ?_
    rw [lintegral_const,one_mul,Measure.restrict_apply_univ,Real.volume_Ico,sub_zero]
  refine ((lintegral_mono h).trans_lt ?_).ne
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The initial segment integrals cancel after integrating
against the invariant collision measure. Only periodic tests are used. -/
theorem translate (hf : Measurable f) (hb : ∀ p, f p ≤ 1) (ht : 0 ≤ t) :
    (∫⁻ p, f (evolve hT t p) ∂vol hT) = ∫⁻ p, f p ∂vol hT := by
  have hm := arc_meas hT hf t
  have e := lintegral_congr_ae (μ := T.mu) (ae_mu.mono fun x hx => exchange hT hf hx ht)
  rw [lintegral_add_left hm,lintegral_add_left (show Measurable (fun x => arc hT f (T.F x) t) from hm.comp measurable_F),
    lintegral_mu_F hT hm (arc_periodic hT f t)] at e
  have he : Measurable (evolve hT t) := (evolve_meas hT).comp (measurable_const.prodMk measurable_id)
  erw [volume_arc hT (hf.comp he),volume_arc hT hf]
  exact congrArg (_ * ·) ((ENNReal.add_right_inj (arc_finite hT hb t)).mp e)

/-- Fixed meas. -/
theorem fixed_meas (t : ℝ) : Measurable (evolve hT t) :=
  (evolve_meas hT).comp (measurable_const.prodMk measurable_id)

/-- Preserves forward. -/
theorem preserves_forward (ht : 0 ≤ t) : MeasurePreserving (evolve hT t) (vol hT) (vol hT) := by
  refine ⟨fixed_meas hT t,?_⟩
  ext A hA
  let f := A.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hA
  have hb (p) : f p ≤ 1 := indicator_le_self _ _ _
  have hi (ν : Measure (Phase T)) : (∫⁻ p, f p ∂ν) = ν A := by
    unfold f
    rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply_univ,one_mul]
  rw [← hi,← hi,lintegral_map hf (fixed_meas hT t),translate hT hf hb ht]

/-- Negative times preserve the same normalized volume
by inversion on the full outgoing domain. -/
theorem preserves (t : ℝ) : MeasurePreserving (evolve hT t) (vol hT) (vol hT) := by
  by_cases h : 0 ≤ t
  · exact preserves_forward hT h
  refine ⟨fixed_meas hT t,?_⟩
  have hp := preserves_forward hT (show 0 ≤ -t by linarith)
  calc
    _ = ((vol hT).map (evolve hT (-t))).map (evolve hT t) := by rw [hp.map_eq]
    _ = (vol hT).map (evolve hT t ∘ evolve hT (-t)) :=
      Measure.map_map (fixed_meas hT t) hp.measurable
    _ = (vol hT).map id := by
      apply Measure.map_congr
      filter_upwards [vol_full hT] with p hp
      rw [Function.comp_apply,evolve_add hT _ _ hp,add_neg_cancel,evolve_zero,id_eq]
    _ = _ := Measure.map_id

end Flows.Billiards3D.Motion

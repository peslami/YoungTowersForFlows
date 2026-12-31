import Flows.Billiards3D.Towers.YoungCoded
import Flows.Framework.ReturnMaps.OriginIntegrals

/-! # Integration through an unshifted return to the billiard rectangle -/

open Set Billiard3D MeasureTheory Real Filter Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Block
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {A : Block (periodic hT)}
    {γ L b B a c K : ℝ} {k : ℕ}
open Volume

/-- Unshifted duration. Include every flight
up to the first positive return. Use zero at points without a return. -/
def duration (A : Block (periodic hT)) (p : A.I × A.J) :=
  (A.orbitAt p).elapsed (A.hit (nextPoint hT) p)

/-- Measurability of the duration. -/
theorem duration_meas (A : Block (periodic hT)) : Measurable A.duration := by
  have h := (A.elapsed_meas (periodic_lengths hT A)).comp
    (measurable_id.prodMk (A.hit_meas (nextPoint_meas hT)))
  simp only [Function.comp_def,id_eq] at h
  unfold duration
  exact h

/-- Integrability of the duration.
The constant observable gives the mean duration from collision volume. -/
theorem duration_integrable (D : Control T) (h₄ : A.Q4 a c K) (ha : 0 < a) (hc : 0 < c) :
    Integrable A.duration A.mass := by
  have h := A.elapsed_volume D h₄ ha hc (measurable_const (a := (1:ℝ≥0∞))) (fun _ => le_rfl)
  simp only [sweep,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ico,sub_zero,
    one_mul,vol_unit,mul_one] at h
  have hf : (∫⁻ p, ENNReal.ofReal (A.duration p) ∂A.mass) ≠ ∞ :=
    h.trans_ne (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr A.positive.ne') ENNReal.ofReal_ne_top)
  have hi := integrable_toReal_of_lintegral_ne_top A.duration_meas.ennreal_ofReal.aemeasurable hf
  exact hi.congr (ae_of_all _ fun p => ENNReal.toReal_ofReal ((A.orbitAt p).elapsed_nonneg _))

/-- A nonnegative segment in either integration convention. -/
theorem segment_sweep {g : Phase T → ℝ} (hg : Measurable g) (hp : ∀ p, 0 ≤ g p)
    (hb : ∀ p, |g p| ≤ 1) (p : A.I × A.J) :
    ENNReal.ofReal ((flow hT).segment g (A.point p) (A.duration p)) =
      sweep hT (fun x => ENNReal.ofReal (g x)) (A.point p) (A.duration p) := by
  have ht : 0 ≤ A.duration p := (A.orbitAt p).elapsed_nonneg _
  have hi := (flow hT).on_interval hg hb (A.point p) 0 (A.duration p)
  have hi' : IntegrableOn (fun s => g ((flow hT).act s (A.point p))) (Ico 0 (A.duration p)) :=
    by
      rw [IntegrableOn,← Measure.restrict_congr_set Ioo_ae_eq_Ico,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hi.1
  rw [BorelFlow.segment,intervalIntegral.integral_of_le ht,← integral_Ico_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun _ => hp _)]
  simp only [sweep,flow_eq hT _ (A.point_domain p)]

/-- Test integral before shifting the origins. -/
theorem duration_volume (D : Control T) (h₄ : A.Q4 a c K) (ha : 0 < a) (hc : 0 < c)
    {g : Phase T → ℝ} (hg : Measurable g) (hp : ∀ p, 0 ≤ g p) (hb : ∀ p, |g p| ≤ 1) :
    (∫ p, (flow hT).segment g (A.point p) (A.duration p) ∂A.mass) =
      ((flat (periodic hT) A.Q)⁻¹ * ENNReal.ofReal (meanTime T)).toReal * ∫ x, g x ∂vol hT := by
  have hi := (flow hT).integrable_segment hg hb A.embedded.measurable
    (duration_integrable D h₄ ha hc)
  have hh (p : A.I × A.J) : 0 ≤ (flow hT).segment g (A.point p) (A.duration p) := by
    rw [BorelFlow.segment,intervalIntegral.integral_of_le (show 0 ≤ A.duration p from (A.orbitAt p).elapsed_nonneg _)]
    exact integral_nonneg (fun _ => hp _)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh) hi.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hg.aestronglyMeasurable,
    ← ENNReal.toReal_mul]
  apply congrArg ENNReal.toReal
  refine (lintegral_congr (segment_sweep (A := A) hg hp hb)).trans ?_
  exact A.elapsed_volume D h₄ ha hc hg.ennreal_ofReal (fun p =>
    (ENNReal.ofReal_le_ofReal (abs_le.mp (hb p)).2).trans_eq ENNReal.ofReal_one)

end Flows.Billiards3D.Section.Block

module

public import Flows.Anosov.Geometry.Model
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Elapsed time and the spatial integral -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

/-- Orbit integral.
Integrate the observable along the orbit over a signed time interval. -/
def total (A : Flow M) (F : M → ℝ) (t : ℝ) (x : M) :=
  ∫ s in (0:ℝ)..t, F (A.act s x)

/-- Time mean.
Divide the orbit integral by the elapsed time. -/
def mean (A : Flow M) (F : M → ℝ) (t : ℝ) (x : M) :=
  t⁻¹ * total A F t x

/-- Continuity of the orbit integral.
Vary the initial point at fixed elapsed time. -/
theorem total_continuous (A : Flow M) (hF : Continuous F) (t : ℝ) :
    Continuous (total A F t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x s => F (A.act s x)) (hF.comp (A.joint.comp continuous_swap)) 0 t

/-- Continuity of the time mean.
Keep the divisor fixed. -/
theorem mean_continuous (A : Flow M) (hF : Continuous F) (t : ℝ) :
    Continuous (mean A F t) :=
  continuous_const.mul (total_continuous A hF t)

/-- Addition of elapsed times.
Translate the second interval along the orbit. -/
theorem total_add (A : Flow M) (hF : Continuous F) (s t : ℝ) (x : M) :
    total A F (s+t) x = total A F s x + total A F t (A.act s x) := by
  have hc : Continuous (fun u => F (A.act u x)) :=
    hF.comp (A.joint.comp (continuous_id.prodMk continuous_const))
  unfold total
  simp_rw [A.add]
  rw [intervalIntegral.integral_comp_add_right (f := fun u => F (A.act u x)),
    zero_add,add_comm t s,intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

/-- Bound on the orbit integral.
Multiply the uniform bound by the absolute elapsed time. -/
theorem total_bound (A : Flow M) (hb : ∀ x, |F x| ≤ B) (t : ℝ) (x : M) :
    |total A F t x| ≤ B * |t| := by
  rw [← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun u _ => (Real.norm_eq_abs _).trans_le (hb (A.act u x)))).trans_eq (by rw [sub_zero])

/-- Bound on the time mean.
Keep the initial uniform bound at every positive time. -/
theorem mean_bound (A : Flow M) (hb : ∀ x, |F x| ≤ B) {t : ℝ} (ht : 0 < t) (x : M) :
    |mean A F t x| ≤ B := by
  rw [mean,abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_comm]
  simpa only [abs_of_pos ht] using total_bound A hb t x

/-- Additivity along orbits.
Allow a Borel observable with additive orbit integrals. -/
def AdditiveTime (A : Flow M) (F : M → ℝ) : Prop :=
  ∀ s t x, total A F (s+t) x = total A F s x + total A F t (A.act s x)

/-- Displacement of additive integrals.
Control both end intervals for a shift of origin. -/
theorem AdditiveTime.shift (ha : AdditiveTime A F) (hb : ∀ x, |F x| ≤ B)
    (s t : ℝ) (x : M) :
    |total A F t (A.act s x) - total A F t x| ≤ B * |s| + B * |s| := by
  have he := ha s t x
  rw [add_comm s t,ha t s] at he
  rw [show total A F t (A.act s x) - total A F t x =
    total A F s (A.act t x) - total A F s x by linarith only [he]]
  exact (abs_sub _ _).trans (add_le_add (total_bound A hb s _) (total_bound A hb s _))

/-- Shift of a continuous observable.
Use the additive formula to bound the displacement. -/
theorem shift_bound (A : Flow M) (hF : Continuous F) (hb : ∀ x, |F x| ≤ B)
    (s t : ℝ) (x : M) :
    |total A F t (A.act s x) - total A F t x| ≤ B * |s| + B * |s| :=
  AdditiveTime.shift (total_add A hF) hb s t x

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]

omit [BorelSpace M] [IsFiniteMeasure μ] in
/-- Spatial integral under time translation.
Use invariance at the specified time. -/
theorem integral_time (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hf : Measurable F) (t : ℝ) : (∫ x, F (A.act t x) ∂μ) = ∫ x, F x ∂μ := by
  rw [← integral_map (ht t).measurable.aemeasurable hf.aestronglyMeasurable,(ht t).map_eq]

/-- Spatial integral of the Borel mean.
Integrate in space before integrating over time. -/
theorem borel_integral (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hF : Measurable F) (hb : ∀ x, |F x| ≤ B) {t : ℝ} (hp : 0 < t) :
    (∫ x, mean A F t x ∂μ) = ∫ x, F x ∂μ := by
  have : CompactSpace M := A.compact
  let S := Ioc (0:ℝ) t
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hc : Measurable (fun y : M × ℝ => F (A.act y.2 y.1)) :=
    hF.comp (A.joint.comp continuous_swap).measurable
  have hi : Integrable (fun y : M × ℝ => F (A.act y.2 y.1)) (μ.prod (volume.restrict S)) :=
    (integrable_const B).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hb _))
  unfold mean total
  simp_rw [intervalIntegral.integral_of_le hp.le]
  rw [integral_const_mul,integral_integral_swap hi]
  simp_rw [integral_time ht hF]
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hp.le,sub_zero,
    inv_mul_cancel_left₀ hp.ne']

/-- Spatial integral of the continuous mean.
Apply the bounded Borel identity. -/
theorem mean_integral (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hF : Continuous F) (hb : ∀ x, |F x| ≤ B) {t : ℝ} (hp : 0 < t) :
    (∫ x, mean A F t x ∂μ) = ∫ x, F x ∂μ :=
  borel_integral ht hF.measurable hb hp

end Flows.Anosov.Visits

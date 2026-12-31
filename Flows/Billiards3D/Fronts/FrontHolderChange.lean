import Flows.Billiards3D.Fronts.FrontHolderEnvelope

/-! # Changing the observation against a bounded front weight -/

open Billiard3D MeasureTheory Set Filter Metric Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion FlightLayer
variable {T : Table} {h : T.FiniteHorizon} {d g : Phase T → ℝ} {δ α L : ℝ}

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {o : X → Phase T}
    {f : X → ℝ} {N A c W t : ℝ} {k q : Phase T → ℝ}

/-- Front estimate for flow tests at a fixed time.
The factor W incorporates the boundary size and time decay. The map o
gives the observed phase at that time. -/
def TestBound (h : T.FiniteHorizon) (ν : Measure X) (o : X → Phase T)
    (f : X → ℝ) (W : ℝ) :=
  ∀ (L : ℝ) (g : Phase T → ℝ), FlowTest (flow h) L g →
    |(∫ x, f x * g (o x) ∂ν) - (∫ x, f x ∂ν) * (∫ p, g p ∂vol h)| ≤ W*L

/-- Weighted change of observation.
The weight need only be bounded on the measured part of the front. -/
theorem change_test (hn : ν univ = 1) (ho : Measurable o)
    (hf : AEStronglyMeasurable f ν) (hN : 0 ≤ N) (hb : ∀ᵐ x ∂ν, |f x| ≤ N)
    (hg : HolderControl g α 1) (ha : 0 < α) (hk : FlowTest (flow h) L k)
    {L' E : ℝ} (hq : FlowTest (flow h) L' q) (he : ∀ p, |g p - k p| ≤ E + q p) :
    |(∫ x, f x * g (o x) ∂ν) - ∫ x, f x * k (o x) ∂ν| ≤
      N * (E + ∫ x, q (o x) ∂ν) := by
  let _ : IsFiniteMeasure ν := ⟨hn.trans_lt ENNReal.one_lt_top⟩
  have hi (v : Phase T → ℝ) (hm : Measurable v) (hv : ∀ p, |v p| ≤ 1) :
      Integrable (fun x => f x * v (o x)) ν := by
    refine (integrable_const N).mono' (hf.mul (hm.comp ho).aestronglyMeasurable) ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hv _)).trans hx
  have hiq : Integrable (fun x => q (o x)) ν :=
    (integrable_const (1:ℝ)).mono' (hq.measurable.comp ho).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using hq.bound (o x))
  have hig := hi g (hg.continuous ha).measurable (fun x => by simpa using hg.bound x)
  have hik := hi k hk.measurable hk.bound
  rw [← integral_sub hig hik,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (hig.sub hik).norm
    (((integrable_const E).add hiq).const_mul N) ?_).trans_eq ?_
  · filter_upwards [hb] with x hx
    simp only [Pi.sub_apply,Pi.add_apply,← mul_sub,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul hx (he _) (abs_nonneg _) hN
  simp only [Pi.add_apply,integral_const_mul,integral_add (integrable_const E) hiq]
  simp [Measure.real,hn]

end Flows.Billiards3D.Front

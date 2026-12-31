module

public import Flows.Framework.Replacement.UnstableCutoff
public import Flows.Framework.Profiles.SmoothReference
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Uniform cutoff estimates at the unstable origins -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Topology
open NaturalExtension
variable {v : X → ℝ → ℝ} {g : M → ℝ} {L : ℝ}
variable {B γ D : ℝ}
variable {χ : ℝ → ℝ} {K : ℝ}

/-- Smoothing kernel.
The bounds used for the cutoff require only continuity and
a uniform size bound in addition to support and normalization. -/
structure Smoothing (χ : ℝ → ℝ) (K : ℝ) : Prop where
  continuous : Continuous χ
  nonneg : ∀ t, 0 ≤ χ t
  mass : (∫ t, χ t) = 1
  support : ∀ t, χ t ≠ 0 → |t| ≤ 1
  size : ∀ t, χ t ≤ K

/-- Smooth choice. Normalize a bump equal to one
on the interval of radius one half. -/
theorem smoothing_exists : ∃ χ : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n χ) ∧ Smoothing χ 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  refine ⟨b.normed volume,fun _ => b.contDiff_normed,b.continuous_normed,
    b.nonneg_normed,b.integral_normed,?_,?_⟩
  · intro s hs
    change s ∈ Function.support (b.normed volume) at hs
    rw [b.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at hs
    exact hs.le
  intro s
  refine (b.normed_le_div_measure_closedBall_rIn volume s).trans ?_
  norm_num [Measure.real_def,Real.volume_closedBall,b]

/-- Interval of translations.
The half-open interval reverses its endpoints under subtraction. -/
theorem cutoff_interval (χ : ℝ → ℝ) (y : ℕ → ι) (s : ℝ) :
    V.cutoff χ y s = ∫ v in Ioc s (s + V.previousTime y), χ v := by
  have he : {v : ℝ | s-v ∈ Ico (-V.previousTime y) 0} = Ioc s (s + V.previousTime y) := by
    ext v
    simp only [mem_ofPred_eq,mem_Ico,mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [cutoff,he,integral_indicator measurableSet_Ioc]

/-- Cutoff range. The integration interval
captures at most the entire mass of the kernel. -/
theorem cutoff_range (hk : Smoothing χ K) (y : ℕ → ι) (s : ℝ) :
    V.cutoff χ y s ∈ Icc (0:ℝ) 1 := by
  have hi : Integrable χ := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hk.mass)
  rw [V.cutoff_interval]
  refine ⟨integral_nonneg hk.nonneg,?_⟩
  exact (integral_mono_measure Measure.restrict_le_self (ae_of_all _ hk.nonneg) hi).trans_eq hk.mass

/-- Support of the cutoff.
Enlarge the preceding time interval by one at each end. -/
theorem cutoff_support (hk : Smoothing χ K) (y : ℕ → ι) (s : ℝ)
    (hs : V.cutoff χ y s ≠ 0) : -V.previousTime y - 1 ≤ s ∧ s ≤ 1 := by
  by_contra hh
  apply hs
  rw [V.cutoff_interval]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  by_contra hn
  have hu := abs_le.mp (hk.support t hn)
  exact hh ⟨by linarith [ht.2,hu.1],by linarith [ht.1,hu.2]⟩

/-- Primitive formula.
The departure time is positive for every symbolic past. -/
theorem cutoff_primitive (hk : Smoothing χ K) (y : ℕ → ι) (s : ℝ) :
    V.cutoff χ y s = (∫ v in (0:ℝ)..(s + V.previousTime y), χ v) -
      ∫ v in (0:ℝ)..s, χ v := by
  have hp : 0 ≤ V.previousTime y := T.positive.le.trans (T.lowerU _ _)
  rw [V.cutoff_interval,intervalIntegral.integral_interval_sub_left
    (hk.continuous.intervalIntegrable _ _) (hk.continuous.intervalIntegrable _ _),
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hp)]

/-- Joint measurability.
Evaluate the continuous primitive at two measurable endpoints. -/
theorem measurable_cutoff (hk : Smoothing χ K) : Measurable (uncurry (V.cutoff χ)) := by
  have hc := intervalIntegral.continuous_primitive (fun a b =>
    hk.continuous.intervalIntegrable a b (μ := volume)) 0
  change Measurable (fun p : (ℕ → ι) × ℝ => V.cutoff χ p.1 p.2)
  simp_rw [V.cutoff_primitive hk]
  exact (hc.measurable.comp (measurable_snd.add (V.measurable_previousTime.comp measurable_fst))).sub
    (hc.measurable.comp measurable_snd)

/-- Uniform height variation.
Only the two changing endpoints enter the bound. -/
theorem cutoff_lip (hk : Smoothing χ K) (y : ℕ → ι) (s t : ℝ) :
    |V.cutoff χ y s - V.cutoff χ y t| ≤ 2*K * |s-t| := by
  let F := fun a => ∫ v in (0:ℝ)..a, χ v
  have hl (a b : ℝ) : |F a - F b| ≤ K * |a-b| := by
    unfold F
    rw [intervalIntegral.integral_interval_sub_left
      (hk.continuous.intervalIntegrable _ _) (hk.continuous.intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun v _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hk.nonneg v)]; exact hk.size v)
  rw [V.cutoff_primitive hk,V.cutoff_primitive hk,sub_sub_sub_comm,two_mul,add_mul]
  have he := hl (s+V.previousTime y) (t+V.previousTime y)
  rw [add_sub_add_right_eq_sub] at he
  exact (abs_sub _ _).trans (add_le_add he (hl s t))

end
end Flows.Framework.YoungStructure.Realization

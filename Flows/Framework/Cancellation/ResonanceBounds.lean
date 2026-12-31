module

public import Flows.Framework.Cancellation.ResonanceCosine
public import Flows.Framework.Recovery.HeightSize
public import Flows.Framework.Profiles.ProfileAverage
public import Flows.Framework.Profiles.OutputGradient
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Size of the resonant profile

Place the same truncated cosine at every future on an unstable
plaque. Its height norm is at most one. On a fixed fraction of
the support the positive-index output has a uniform lower bound
in the square integral norm. -/

@[expose] public section
open MeasureTheory Real Set Function
open scoped ENNReal
noncomputable section
namespace Flows.Framework.Resonance
variable {r c Q : ℝ} {j : ℕ}

/-- Square integral on a support.
A uniform bound costs the measure of the support. -/
theorem square_on_support {v : ℝ → ℝ} {S : Set ℝ} {A : ℝ} (hv : MemLp v 2 volume)
    (hm : MeasurableSet S) (hi : volume S ≠ ⊤) (hs : support v ⊆ S)
    (hb : ∀ s, |v s| ≤ A) : (∫ s, v s ^ 2) ≤ volume.real S * A^2 := by
  rw [← smul_eq_mul,← setIntegral_const]
  have hzero (s : ℝ) (hh : s ∉ S) : v s ^ 2 = 0 := by
    have h : v s = 0 := by_contra (fun hn => hh (hs hn))
    rw [h]; norm_num
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun s => v s ^ 2) hzero]
  apply setIntegral_mono_on hv.integrable_sq.integrableOn (integrableOn_const hi) hm
  exact fun s _ => sq_le_sq.mpr ((hb s).trans (le_abs_self _))

/-- Pointwise bound for the input.
Truncation preserves the bound by the amplitude. -/
theorem truncated_bound (hc : 0 < c) (r s : ℝ) : |truncated r c s| ≤ c := by
  by_cases hs : s ∈ Icc (-(1:ℝ)/2) (1/2)
  · rw [truncated,indicator_of_mem hs,abs_mul,abs_of_pos hc]
    exact mul_le_of_le_one_right hc.le (abs_cos_le_one _)
  rw [truncated,indicator_of_notMem hs,abs_zero]
  exact hc.le

/-- Measurability of the input.
Restrict a continuous function to the closed interval. -/
theorem truncated_measurable (r c : ℝ) : Measurable (truncated r c) := by
  unfold truncated oscillation
  exact Measurable.indicator (by fun_prop) measurableSet_Icc

/-- Height norm on a unit interval.
The height norm is at most the amplitude. -/
theorem truncated_height (hc : 0 < c) (r : ℝ) : HeightBound (truncated r c) c := by
  have hi : MemLp (truncated r c) 2 volume := by
    rw [truncated,memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
    exact MemLp.of_bound (by unfold oscillation; fun_prop) c (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos hc]
      exact mul_le_of_le_one_right hc.le (abs_cos_le_one _))
  have hs : support (truncated r c) ⊆ Icc (-(1:ℝ)/2) (1/2) := support_indicator_subset
  refine ⟨hc.le,hi.integrable_sq,?_⟩
  have h := square_on_support hi measurableSet_Icc measure_Icc_lt_top.ne hs (truncated_bound hc r)
  norm_num [Real.volume_real_Icc] at h
  exact h

/-- Unit amplitude on any plaque.
The future variation vanishes identically. -/
theorem truncated_profile (X : Type*) [MetricSpace X] [MeasurableSpace X] {Y : Type*}
    (y : Y) (r : ℝ) (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ u : Profile X Y, u.past = y ∧ (∀ x, u.value x = truncated r c) ∧
      ∀ γ, u.Amplitude γ 1 := by
  have hs (s : ℝ) (h : 1 ≤ |s|) : truncated r c s = 0 := by
    have hn : s ∉ Icc (-(1:ℝ)/2) (1/2) := by
      intro hh
      have : |s| ≤ 1/2 := abs_le.mpr (by simpa only [neg_div,mem_Icc] using hh)
      linarith
    exact indicator_of_notMem hn _
  refine ⟨⟨y,fun _ => truncated r c,(truncated_measurable r c).comp measurable_snd,
    1,c,le_rfl,hc,fun _ => hs,fun _ => truncated_height hc r⟩,rfl,fun _ => rfl,
    fun γ => ⟨fun _ => hs,c,0,hc.le,le_rfl,by linarith,fun _ => truncated_height hc r,?_⟩⟩
  intro x z
  simp [HeightBound]

/-- Positive-index output.
Apply the dyadic output operator to the cosine at its own width. -/
def resonantOutput (Q : ℝ) (j : ℕ) (c : ℝ) :=
  heightOutput Q j (truncated (dyadicWidth Q j) c)

/-- Square integrability of the output.
Apply the height estimate for the dyadic output. -/
theorem output_integrable (hc : 0 < c) (Q : ℝ) (j : ℕ) :
    MemLp (resonantOutput Q j c) 2 volume := by
  have hm := truncated_measurable (dyadicWidth Q j) c
  have ha := measurable_average hm (dyadicWidth Q j)
  have he : Measurable (resonantOutput Q j c) := by
    unfold resonantOutput heightOutput
    by_cases h : j = 0
    · simp only [ite_eq_left h]
      exact ha
    simp only [ite_eq_right h]
    exact ha.sub (ha.comp (measurable_id.sub measurable_const))
  exact (memLp_two_iff_integrable_sq he.aestronglyMeasurable).mpr
    (height_output_bound (truncated_height hc _) hm Q j).2.1

/-- Positive uniform lower bound.
For every fixed positive amplitude the lower bound is
independent of the width once it is at most one sixteenth. -/
theorem output_lower (hj : j ≠ 0) (hc : 0 < c) (hr : 16*dyadicWidth Q j ≤ 1) :
    0 < 4*c/π^2 ∧ 4*c/π^2 ≤ heightSize (resonantOutput Q j c) := by
  let r := dyadicWidth Q j
  let a := -1/2+2*r
  let b := 1/2-2*r
  have h : 16*r ≤ 1 := hr
  have hpos : 0 < r := by unfold r dyadicWidth; positivity
  have hab : a ≤ b := by unfold a b; linarith
  have he := cosine_square hpos a b
  have hl : (1:ℝ)/4 ≤ ∫ s in a..b, oscillation r s ^ 2 := by
    have ht : r/(2*π) ≤ r := div_le_self hpos.le (by linarith [Real.pi_gt_three])
    unfold a b at *
    linarith
  refine ⟨by positivity,Real.le_sqrt_of_sq_le ?_⟩
  rw [show (4*c/π^2)^2 = (8*c/π^2)^2 * (1/4) by ring]
  refine (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := Ioc a b) (output_integrable hc Q j).integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _))
  rw [← intervalIntegral.integral_of_le hab]
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hab,mem_Icc] at hs
  unfold a b at hs
  have hs' : |s| + 2*dyadicWidth Q j ≤ 1/2 := by
    change |s| + 2*r ≤ 1/2
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith [hs.1,hs.2]
  simp only [resonantOutput,r,output_inside Q hj c hs',mul_pow]

end Flows.Framework.Resonance

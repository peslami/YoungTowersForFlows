module

public import Flows.Framework.Obstructions.ObstructionContinuationPhase
public import Flows.Framework.Replacement.TowerInput

/-! # A zero of the denominator rules out exponential correlation decay -/

@[expose] public section
open MeasureTheory Set Filter Function Metric
open scoped Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
variable {r c b : ℝ} {A D : ℂ → ℂ} {z₀ : ℂ}

/-- Identity on a disk.
An identity on its intersection with the right half-plane extends throughout the disk. -/
theorem disk_identity (hr : 0 < r)
    (hA : AnalyticOnNhd ℂ A (ball 0 r)) (hD : AnalyticOnNhd ℂ D (ball 0 r))
    (he : ∀ z ∈ ball (0 : ℂ) r, 0 < z.re → A z = D z) : EqOn A D (ball 0 r) := by
  let u : ℂ := ↑(r/2)
  have hu : u ∈ ball (0 : ℂ) r := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hp : 0 < u.re := half_pos hr
  apply hA.eqOn_of_preconnected_of_eventuallyEq hD (convex_ball _ _).isPreconnected hu
  filter_upwards [isOpen_ball.mem_nhds hu,
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp] with z hz hz'
  exact he z hz hz'

/-- Translated disk.
The translation into the continuation domain avoids the origin. -/
theorem translated_disk (hrc : r < c) (hrb : r < b) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    (↑b * Complex.I + z) ∈ {w : ℂ | -c < w.re ∧ w ≠ 0} := by
  rw [mem_ball,dist_zero_right] at hz
  have hr := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
  have hi := (neg_le_abs z.im).trans (Complex.abs_im_le_norm z)
  constructor
  · simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,mul_zero,
      zero_mul,sub_zero,zero_add]
    linarith
  intro he
  have ha := congrArg Complex.im he
  simp at ha
  linarith

/-- Incompatible analytic identities.
Multiply by the renewal denominator before extending the identity.
At its zero the right side retains the two nonzero height factors. -/
theorem incompatible {χ : ℝ → ℝ} {l : ℝ} (h : Cutoff χ l)
    (hr : 0 < r) (hrc : r < c) (hrb : r < b)
    (hA : AnalyticOnNhd ℂ A (ball 0 r)) (hD : AnalyticOnNhd ℂ D (ball 0 r))
    (hz₀ : z₀ ∈ ball (0 : ℂ) r) (hD₀ : D z₀ = 0) (hA₀ : A z₀ ≠ 0)
    (hp : cutoffTransform χ (↑b * Complex.I + z₀) ≠ 0)
    (hn : cutoffTransform χ (-(↑b * Complex.I + z₀)) ≠ 0)
    {H S : ℂ → ℂ} {m : ℂ} (hm : m ≠ 0)
    (hH : AnalyticOnNhd ℂ H {w | -c < w.re ∧ w ≠ 0})
    (he : ∀ z ∈ ball (0 : ℂ) r, 0 < z.re → D z * (1 + S z) = A z)
    (hf : ∀ z ∈ ball (0 : ℂ) r, 0 < z.re →
      let w := ↑b * Complex.I + z
      H w = (baseline χ w + cutoffTransform χ w * cutoffTransform χ (-w) * S z) / m) :
    False := by
  let W := fun z : ℂ => ↑b * Complex.I + z
  let K := fun z => cutoffTransform χ (W z) * cutoffTransform χ (-W z)
  have hw (z : ℂ) : AnalyticAt ℂ W z := analyticAt_const.add analyticAt_id
  have hk (z : ℂ) : AnalyticAt ℂ K z :=
    ((h.entire _).comp (hw z)).mul ((h.entire _).comp (hw z).neg)
  let L := fun z => D z * (H (W z) * m - baseline χ (W z) + K z)
  let R := fun z => K z * A z
  have hl : AnalyticOnNhd ℂ L (ball 0 r) := fun z hz =>
    (hD z hz).mul (((((hH _ (translated_disk hrc hrb hz)).comp (hw z)).mul
      analyticAt_const).sub ((h.baseline_entire _).comp (hw z))).add (hk z))
  have hr' : AnalyticOnNhd ℂ R (ball 0 r) := fun z hz => (hk z).mul (hA z hz)
  have hh : EqOn L R (ball 0 r) := by
    refine disk_identity hr hl hr' ?_
    intro z hz hx
    have hi : H (W z) * m = baseline χ (W z) + K z * S z :=
      (eq_div_iff hm).mp (hf z hz hx)
    unfold L R
    rw [hi,← he z hz hx]
    ring
  have hv := hh hz₀
  unfold L R at hv
  rw [hD₀,zero_mul] at hv
  exact mul_ne_zero (mul_ne_zero hp hn) hA₀ hv.symm

variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι} (V : T.Realization)
    (y₀ : Y)

/-- Failure of exponential decay.
Choose the height test after selecting the translated zero of the denominator.
No constant can approximate the uncentered correlation at the prescribed rate. -/
theorem contradiction (hc : 0 < c) (hr : 0 < r) (hrc : r < c) (hrb : r < b)
    (hA : AnalyticOnNhd ℂ A (ball 0 r)) (hD : AnalyticOnNhd ℂ D (ball 0 r))
    (hz₀ : z₀ ∈ ball (0 : ℂ) r) (hD₀ : D z₀ = 0) (hA₀ : A z₀ ≠ 0)
    (he : ∀ z ∈ ball (0 : ℂ) r, 0 < z.re →
      D z * (1 + ∑' j : ℕ, ∫ x, arrivalTerm T.F T.B.timeS (phaseTest T y₀ b)
        (phaseTest T y₀ (-b)) (↑b * Complex.I + z) j x ∂T.ν) = A z) :
    ∃ χ : ℝ → ℝ, Cutoff χ T.c ∧ ¬ ∃ a : ℂ, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖uncentered V χ (phaseTest T y₀ b) (phaseTest T y₀ (-b)) t - a‖ ≤
        C * Real.exp (-c*t) := by
  obtain ⟨χ,h,hp,hn⟩ := exists_cutoff T.positive (↑b * Complex.I + z₀)
  refine ⟨χ,h,fun hd => ?_⟩
  have hF := phaseTest_measurable T y₀ b
  have hf := phaseTest_bound T y₀ b
  have hG := phaseTest_measurable T y₀ (-b)
  have hg := phaseTest_bound T y₀ (-b)
  obtain ⟨H,hH,hh⟩ := continuation hc
    (fun _ hz => integrable_uncentered V h hF hf hG hg hz) hd
  have hm : (↑(∫ x, T.B.timeS x ∂T.ν) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr V.input_mean_pos.ne'
  refine incompatible h hr hrc hrb hA hD hz₀ hD₀ hA₀ hp hn hm hH he ?_
  intro z _ hz w
  have hw : 0 < w.re := by simpa [w]
  rw [hh _ hw,laplace_uncentered V h hF hf hG hg hw]
  simp only [phaseTest_cancel,integral_const,Measure.real,T.mass,ENNReal.toReal_one,
    one_smul,mul_one,arrivalTerm,w]

end
end Flows.Framework.YoungStructure.Obstruction

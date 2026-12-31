module

public import Flows.Anosov.RelativeMotion.RelativeArcRatio

/-! # Integration over unstable subintervals -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {V : Volume M} {h : Reference A V}
    {R : TestArc P} {x G l B p q z t : ℝ} {T : Chain A}
    {u v D c : ℝ} {I K : Set ℝ} {C : ℝ≥0∞}

/-- Integrated majorant.
Use the uniform integral bound on the geometric series. -/
theorem integrated_majorant {f : ℝ → ℝ} {j : ℕ → ℝ → ℝ}
    (hI : OrdConnected I) (hi : I ⊆ K) (hk : volume K < ∞)
    (hu : u ∈ I) (hv : v ∈ I) (huv : u ≤ v)
    (hc : 0 ≤ c) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hj : ∀ n x, 0 ≤ j n x) (hC : C < ∞)
    (h : (∫⁻ x in I, ∑' i, ENNReal.ofReal (j i x)) ≤ C)
    (hf : ∀ᵐ x ∂volume.restrict I, Summable (fun i => j i x) ∧
      |f x| ≤ (B + D * (∑' i, j i x)) * c) :
    |∫ x in u..v, f x| ≤
      (ENNReal.ofReal B * volume K + ENNReal.ofReal D * C).toReal * c := by
  rw [intervalIntegral.integral_of_le huv,← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  let L := ENNReal.ofReal B * volume K + ENNReal.ofReal D * C
  have hl : L ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨(ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk).ne,
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC).ne⟩
  rw [← ENNReal.toReal_ofReal hc,← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top hl ENNReal.ofReal_ne_top)
  refine (lintegral_mono_set (Ioc_subset_Icc_self.trans (hI.out hu hv))).trans ?_
  let g := fun x => ∑' i, ENNReal.ofReal (j i x)
  refine le_trans (b := ∫⁻ x in I,
    (ENNReal.ofReal B + ENNReal.ofReal D * g x) * ENNReal.ofReal c) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [hf] with x hx
    rw [Real.norm_eq_abs]
    refine (ENNReal.ofReal_le_ofReal hx.2).trans_eq ?_
    have hp : 0 ≤ ∑' i, j i x := tsum_nonneg (fun i => hj i x)
    rw [ENNReal.ofReal_mul (add_nonneg hb (mul_nonneg hd hp)),
      ENNReal.ofReal_add hb (mul_nonneg hd hp),ENNReal.ofReal_mul hd,
      ENNReal.ofReal_tsum_of_nonneg (fun i => hj i x) hx.1]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left measurable_const,lintegral_const,
    Measure.restrict_apply_univ,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_left (add_le_add (mul_le_mul_right (measure_mono hi) _)
    (mul_le_mul_right h _)) _

/-- Four sides.
Combine both horizontal and vertical estimates. -/
theorem TestArc.four (R : TestArc P) {r : ℝ} (hr : 0 < r)
    (hb : 0 ≤ B)
    (hB : ∀ u ∈ labels R.U, ∀ v ∈ labels R.U,
      |horizontal R.U u v| ≤ B ∧ |vertical R.U u v| ≤ B)
    (hC : C < ∞)
    (hj : (∫⁻ x in R.I, ∑' i : ℕ, ENNReal.ofReal (P.q^i * h.jac i (R.point x))) ≤ C)
    (hw : ∀ᵐ x ∂volume.restrict R.I, ∃ T, R.AtLabel h x G l T ∧
        ¬ R.detected x (T.linearPart R.U (R.W x) x R.y))
    (hp : p ∈ R.J) (hq : q ∈ R.J) (hpq : r ≤ q-p)
    (hu : u ∈ R.I) (hv : v ∈ R.I) (huv : u ≤ v)
    (hz : z ∈ R.J) (ht : t ∈ R.J) (hzt : z < t) :
    |(A.coefficients R.U.b).time u v z t| ≤
      ((ENNReal.ofReal (2*B/(r * exp (-P.D)) * exp P.D) * volume (ball (0:ℝ) R.U.r) +
        ENNReal.ofReal ((exp P.D / exp (-P.D) + 1) * P.termBound G) * C).toReal +
        2 * B) * (t-z) := by
  have hi := R.inner.trans (inner_labels R.U)
  have hk : R.J ⊆ labels R.U := R.inside.trans (Ioo_subset_Icc_self.trans
    (R.full.trans (inner_labels R.U)))
  rw [four_sides (hi hu) (hi hv) (hk hz) (hk ht),add_mul]
  have hg : 0 < P.termBound G := zero_lt_one.trans_le (le_max_right _ _)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · apply integrated_majorant R.first R.inner measure_ball_lt_top hu hv huv
      (sub_nonneg.mpr hzt.le) (by positivity) (by positivity)
      (fun i x => mul_nonneg (pow_nonneg P.positive.le i) (h.jac_pos _ _).le) hC hj
    filter_upwards [hw] with x hx
    obtain ⟨T,hx,hh⟩ := hx
    have hx' := hx.horizontal hh (fun y hy => (hB _ (hi hx.inside) _ (hk hy)).1)
      hp hq (sub_pos.mp (hr.trans_le hpq)) hz ht hzt
    refine ⟨hx.summable,hx'.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (add_le_add_left
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (mul_le_mul_of_nonneg_right hpq (exp_pos _).le)) (exp_pos _).le) _)
      (sub_nonneg.mpr hzt.le)
  rw [← Real.norm_eq_abs,← abs_of_pos (sub_pos.mpr hzt)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro w hw
  have hw' := hk (R.second.uIcc_subset hz ht (uIoc_subset_uIcc hw))
  rw [Real.norm_eq_abs,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hB _ (hi hv) _ hw').2 (hB _ (hi hu) _ hw').2)

end Flows.Anosov.Relative

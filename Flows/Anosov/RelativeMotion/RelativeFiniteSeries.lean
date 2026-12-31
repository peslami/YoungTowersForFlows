module

public import Flows.Anosov.RelativeMotion.RelativeArcSeries
public import Flows.Anosov.RelativeMotion.RelativeCriterion

/-! # A series criterion for finite discounted integral -/

@[expose] public section
open Set Metric MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {P : Parameters A} {δ : ℝ}

/-- Finiteness criterion.
Compare the integral with the discrete series in both directions. -/
theorem finite_series_iff (h : Reference A V)
    (hd : ∀ x, DifferentiableAt ℝ (fun t => log (h.jac t x)) 0)
    (hc : Continuous (divergence h)) (x : M) (δ : ℝ) :
    improper A (signed (divergence h) δ true) x ≠ ∞ ↔
    Summable (fun i : ℕ => (exp (-δ))^i * h.jac i x) := by
  let := A.compact
  let F := signed (divergence h) δ true
  have hf : Continuous F := hc.sub continuous_const
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hb (p) : |F p| ≤ B := by simpa only [Real.norm_eq_abs] using hB p (mem_univ p)
  have hg (i : ℕ) : exp (total A F i x) = (exp (-δ))^i * h.jac i x := by
    rw [← Real.exp_nat_mul,mul_comm (i:ℝ)]
    exact jac_sample h hd hc δ i x
  constructor
  · intro hx
    simpa only [hg] using (sample_bound hf hb hx).1
  intro hs
  have ht := (improper_series A hf hb ((abs_nonneg _).trans (hb x)) x).2
  simp only [hg,← ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (pow_nonneg (exp_pos (-δ)).le i) (h.jac_pos i x).le) hs] at ht
  exact (ht.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne

/-- Positive discount.
Apply summability for almost every arc label. -/
theorem TestArc.finite_ae (R : TestArc P) (h : Reference A V)
    (hd : ∀ x, DifferentiableAt ℝ (fun t => log (h.jac t x)) 0)
    (hc : Continuous (divergence h)) (hδ : 0 < δ) :
    ∀ᵐ x ∂volume.restrict R.I, improper A (signed (divergence h) δ true) (R.point x) ≠ ∞ := by
  obtain ⟨_,_,hs⟩ := P.arc_series h R.U |R.s| (exp_pos (-δ)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)) R.chart
  filter_upwards [(hs R rfl le_rfl).2] with x hx
  exact (finite_series_iff h hd hc (R.point x) δ).mpr hx

end Flows.Anosov.Relative

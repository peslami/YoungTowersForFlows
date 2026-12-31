module

public import Flows.Anosov.RelativeMotion.RelativeTestLimit
public import Flows.Anosov.Visits.VisitsDivergence

/-! # Discounted Jacobians -/

@[expose] public section
open Set Filter Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Relative
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {δ B q : ℝ} {x : M}

/-- Integer time sum.
Use the lower integral bound over one unit of time. -/
theorem sample_bound {F : M → ℝ} (hc : Continuous F) (hf : ∀ p, |F p| ≤ B)
    (hx : improper A F x ≠ ∞) :
    Summable (fun i : ℕ => exp (total A F i x)) ∧
    ∑' i : ℕ, exp (total A F i x) ≤ exp B * (improper A F x).toReal := by
  have hl := (improper_series A hc hf ((abs_nonneg _).trans (hf x)) x).1
  have hs : ∑' n : ℕ, ENNReal.ofReal (exp (total A F n x)) ≠ ∞ := by
    intro he
    rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'] at hl
    exact hx (top_unique hl)
  have ht : Summable (fun i : ℕ => exp (total A F i x)) := by
    simpa only [ENNReal.toReal_ofReal (exp_pos _).le] using ENNReal.summable_toReal hs
  refine ⟨ht,?_⟩
  have hd := ENNReal.toReal_mono hx hl
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le,
    ← ENNReal.ofReal_tsum_of_nonneg (fun i => (exp_pos _).le) ht,
    ENNReal.toReal_ofReal (tsum_nonneg (fun _ => (exp_pos _).le)),exp_neg,
    inv_mul_le_iff₀ (exp_pos _)] at hd
  exact hd

/-- Jacobian at integer times.
Separate the exponential discount. -/
theorem jac_sample (h : Reference A V)
    (hd : ∀ x, DifferentiableAt ℝ (fun t => log (h.jac t x)) 0)
    (hc : Continuous (divergence h)) (δ t : ℝ) (x : M) :
    exp (total A (signed (divergence h) δ true) t x) = exp (-δ*t) * h.jac t x := by
  simpa only [future,one_mul,ite_true,Real.rpow_one] using
    (signed_identity (δ := δ) (ρ := 1) A hc (jac_exponential h hd hc t x) true)

/-- Discounted series.
Control its sum by the improper integral. -/
theorem jac_series (h : Reference A V)
    (hd : ∀ x, DifferentiableAt ℝ (fun t => log (h.jac t x)) 0)
    (hc : Continuous (divergence h))
    (hf : ∀ p, |signed (divergence h) δ true p| ≤ B)
    (hx : improper A (signed (divergence h) δ true) x ≠ ∞) :
    Summable (fun i : ℕ => exp (-δ*i) * h.jac i x) ∧
    ∑' i : ℕ, exp (-δ*i) * h.jac i x ≤
      exp B * (improper A (signed (divergence h) δ true) x).toReal := by
  have hs : Continuous (signed (divergence h) δ true) := hc.sub continuous_const
  simpa only [jac_sample h hd hc] using sample_bound hs hf hx

/-- Geometric majorant.
Deduce the summability needed for the projected derivative. -/
theorem jac_growth (h : Reference A V)
    (hd : ∀ x, DifferentiableAt ℝ (fun t => log (h.jac t x)) 0)
    (hc : Continuous (divergence h))
    (hx : improper A (signed (divergence h) δ true) x ≠ ∞) :
    (∃ C > 0, ∀ i : ℕ, h.jac i x ≤ C * exp (δ*i)) ∧
    ∀ q ∈ Icc 0 (exp (-δ)), Summable (fun i : ℕ => q^i * h.jac i x) := by
  have : CompactSpace M := A.compact
  have hs : Continuous (signed (divergence h) δ true) := hc.sub continuous_const
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuousOn
  obtain ⟨hf,hu⟩ := jac_series h hd hc (B := B)
    (fun p => by simpa only [Real.norm_eq_abs] using hB p (mem_univ p)) hx
  constructor
  · refine ⟨exp B * (improper A (signed (divergence h) δ true) x).toReal + 1,
      by positivity,fun i => ?_⟩
    have hi := (hf.le_tsum i (fun j _ => mul_nonneg (exp_pos _).le
      (h.jac_pos _ _).le)).trans (hu.trans (lt_add_one _).le)
    rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_comm (exp (δ*i))] at hi
    exact hi
  intro q hq
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg hq.1 _) (h.jac_pos _ _).le)
    (fun i => mul_le_mul_of_nonneg_right ?_ (h.jac_pos _ _).le) hf
  rw [mul_comm (-δ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ hq.1 hq.2 _

end Flows.Anosov.Relative

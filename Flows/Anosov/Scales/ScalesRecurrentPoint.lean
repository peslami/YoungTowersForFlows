module

public import Flows.Anosov.Scales.VisitsWitness
public import Flows.Anosov.Scales.ScalesLateVisits
public import Flows.Anosov.RelativeMotion.RelativeDiscount

/-! # Growth at recurrent points -/

@[expose] public section
open Set Real Filter MeasureTheory Metric
open scoped ENNReal Topology NNReal
noncomputable section
namespace Flows.Anosov.Scales
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {δ D ν η : ℝ} {φ : ℝ → ℝ} {K : ℝ≥0} {x : M}

/-- Uniform growth on the cutoff support.
Apply the bound on the discounted Jacobian series. -/
theorem cutoff_growth (h : Reference A V)
    (hd : ∀ p, DifferentiableAt ℝ (fun t => log (h.jac t p)) 0)
    (hc : Continuous (divergence h)) (δ : ℝ) (hz : ∀ᶠ u in 𝓝[≥] (0:ℝ), φ u = 0) :
    ∃ C > 0, ∀ r : M, 0 < φ (reciprocal A (signed (divergence h) δ true) r) →
      ∀ i : ℕ, h.jac i r ≤ C * exp (δ*i) := by
  let := A.compact
  let F := signed (divergence h) δ true
  have hf : Continuous F := hc.sub continuous_const
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨C,hC,hu⟩ := cutoff_bound hz
  refine ⟨exp B * C,by positivity,?_⟩
  intro r hr i
  have hv := hu (improper A F r) hr.ne'
  have hm : (improper A F r).toReal ≤ C :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq (ENNReal.toReal_ofReal hC.le)
  obtain ⟨hs,he⟩ := Relative.jac_series h hd hc (B := B) (δ := δ)
    (fun p => by simpa only [Real.norm_eq_abs] using hB p (mem_univ p))
    (ne_of_lt (hv.trans_lt ENNReal.ofReal_lt_top))
  have hi := (hs.le_tsum i (fun j _ => mul_nonneg (exp_pos _).le (h.jac_pos _ _).le)).trans
    (he.trans (mul_le_mul_of_nonneg_left hm (exp_pos _).le))
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_comm (exp (δ*i))] at hi
  exact hi

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ]

/-- Recurrent point.
Intersect the positive set with the full measure set of late visits. -/
theorem recurrent_point (h : Reference A V)
    (hd : ∀ p, DifferentiableAt ℝ (fun t => log (h.jac t p)) 0)
    (ht : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ)
    (hc : Continuous (divergence h))
    (hF : Framework.HolderControl (signed (divergence h) δ true) η D) (hη : 0 < η)
    (hν : 0 < ν) (hf : Cutoff K φ) (hz : ∀ᶠ u in 𝓝[≥] (0:ℝ), φ u = 0) :
    ∃ C > 0, ∀ x : M, improper A (signed (divergence h) δ true) x ≠ ∞ →
      (∀ᶠ u in 𝓝 (reciprocal A (signed (divergence h) δ true) x), φ u = 1) →
      Pullbacks A μ (signed (divergence h) δ true) x ν →
      ∀ U : Set M, IsOpen U → x ∈ U →
        ∃ r ∈ U, Late A r ∧ φ (reciprocal A (signed (divergence h) δ true) r) = 1 ∧
          ∀ i : ℕ, h.jac i r ≤ C * exp (δ*i) := by
  obtain ⟨C,hC,hg⟩ := cutoff_growth h hd hc δ hz
  refine ⟨C,hC,?_⟩
  intro x hx hp ha U hu hU
  have hm := hf.positive_set hF hη hν hx hp ha hu hU
  have hs := ae_iff.mp (late_ae ht he)
  by_contra! hh
  refine hm.not_ge ((measure_mono ?_).trans_eq hs)
  rintro r ⟨hr,hφ⟩ hLate
  obtain ⟨i,hi⟩ := hh r hr hLate hφ
  exact hi.not_ge (hg r (zero_lt_one.trans_eq hφ.symm) i)

end Flows.Anosov.Scales

module

public import Flows.Anosov.Visits.VisitsWeightedCover

/-! # Decay of exponentials of shifted visits -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology NNReal
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F χ : M → ℝ} {K : ℝ≥0} {φ : ℝ → ℝ} {B H η a τ C : ℝ}

omit [MetricSpace M] [ChartedSpace Space M] [BorelSpace M] in
/-- Shifted visit bound.
Check negativity of the shifted mean and boundedness of the observable. -/
theorem Visit.rate (h : Visit χ) (hμ : μ univ = 1)
    (ha : 0 < a) (hm : a < (∫ p, χ p ∂μ)/3) :
    (∀ p, |2*a - χ p| ≤ |2*a| + 1) ∧ (∫ p, 2*a - χ p ∂μ) < 0 := by
  have hb (p : M) : |χ p| ≤ 1 := by
    rw [abs_of_nonneg (h.bounds p).1]
    exact (h.bounds p).2
  have hi : Integrable χ μ := (integrable_const (1:ℝ)).mono' h.measurable.aestronglyMeasurable
    (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hb p)
  refine ⟨fun p => (abs_sub _ _).trans (add_le_add le_rfl (hb p)),?_⟩
  have hu : μ.real univ = 1 := by simp [Measure.real,hμ]
  rw [integral_sub (integrable_const _) hi,integral_const,hu,one_smul]
  linarith

/-- Decay for the cutoff visit.
Choose the exponent using both the loss and the fractional power estimate. -/
theorem Cutoff.rate (h : Cutoff K φ) (hχ : Visit χ)
    (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hw : ∀ p, Nonempty (ProductChart A μ p))
    (hη : 0 < η) (hh : Framework.HolderControl χ η H) (hF : Framework.HolderControl F η B)
    (hτ : 0 < τ) (hC : 0 ≤ C) (hi : (∫⁻ x, (improper A F x)^τ ∂μ) ≤ ENNReal.ofReal C)
    (ha : 0 < a) (hm : a < (∫ p, visits A F χ φ p ∂μ)/3) :
    ∃ ρ D c : ℝ, 0 < ρ ∧ 0 < D ∧ 0 < c ∧ ∀ t, 0 ≤ t →
      moment A μ (fun p => 2*a - visits A F χ φ p) ρ t ≤ D * exp (-c*t) := by
  have hc := hF.continuous hη
  have hv := h.visit hχ A hc
  obtain ⟨hb,hn⟩ := hv.rate hμ ha hm
  have hg : Measurable (fun p => 2*a - visits A F χ φ p) := measurable_const.sub hv.measurable
  have hf := (improper_finite A hc hτ hi).mono (fun _ hp => hp.ne)
  obtain ⟨L,hL,hv'⟩ := h.variation hχ A hh hF hη (2*a)
  obtain ⟨D,hD,hd⟩ := hv'.product ht hμ hc hg hb hf hC hi hw
  let ε := min 1 (τ / (2*(L+1)))
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  obtain ⟨ρ,E,c,hr,hd',hh'⟩ := doubled_exponent ht he hμ hg hb hn hD hε (by
    intro r h
    have hu := (le_div_iff₀ (by positivity : 0 < 2*(L+1))).mp (h.2.trans (min_le_right _ _))
    exact hd r ⟨h.1,h.2.trans (min_le_left _ _)⟩ (by linarith [h.1]))
  refine ⟨ρ,exp E,c,hr.1,exp_pos _,hd',fun t ht' => (hh' t ht').trans_eq ?_⟩
  rw [← exp_add]
  congr 1
  ring

end Flows.Anosov.Visits

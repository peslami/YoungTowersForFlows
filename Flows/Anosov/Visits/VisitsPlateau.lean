module

public import Flows.Anosov.Visits.VisitsPositiveThickening

/-! # The ordinary visit and the cutoff plateau -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open scoped NNReal
variable {K : ℝ≥0} {φ : ℝ → ℝ} {χ : M → ℝ} {x : M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]

omit [MetricSpace M] [ChartedSpace Space M] [BorelSpace M] in
/-- For Lemma 12.3. Positive visit integral.
Use positivity on a set of positive measure. -/
theorem Visit.positive (h : Visit χ) (hp : 0 < μ {x | 0 < χ x}) :
    0 < ∫ x, χ x ∂μ := by
  have hi : Integrable χ μ :=
    (integrable_const (1:ℝ)).mono' h.measurable.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (h.bounds p).1]; exact (h.bounds p).2)
  rw [integral_pos_iff_support_of_nonneg (fun p => (h.bounds p).1) hi]
  exact hp.trans_le (measure_mono (fun p hp' => (show 0 < χ p from hp').ne'))

omit [ChartedSpace Space M] [BorelSpace M] in
/-- Ordinary visits.
Use full support at a point of strict positivity. -/
theorem Visit.ordinary [Measure.IsOpenPosMeasure μ] (h : Visit χ)
    (hp : ∀ᶠ p in 𝓝 x, 0 < χ p) : 0 < ∫ p, χ p ∂μ :=
  h.positive (μ.measure_pos_of_mem_nhds hp)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Persistence of the plateau.
Use monotonicity to enlarge the allowed range of the improper integral. -/
theorem Cutoff.threshold (h : Cutoff K φ) (hF : Continuous F) (hb : ∀ p, |F p| ≤ B)
    (hx : improper A F x ≠ ∞) (hp : ∀ᶠ u in 𝓝 (reciprocal A F x), φ u = 1) :
    ∃ D : ℝ, (improper A F x).toReal < D ∧
      ∀ y, improper A F y ≤ ENNReal.ofReal D → φ (reciprocal A F y) = 1 := by
  have hpos (p : M) : 0 < improper A F p :=
    (ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le (improper_lower A hF hb
      ((abs_nonneg _).trans (hb p)) p)
  have hx' := ENNReal.toReal_pos (hpos x).ne' hx
  let b := (improper A F x).toReal
  have ht : Tendsto (fun u : ℝ => u⁻¹) (𝓝[>] b) (𝓝 (reciprocal A F x)) :=
    (continuousAt_inv₀ hx'.ne').continuousWithinAt
  obtain ⟨D,hD,hp'⟩ := ((show ∀ᶠ u in 𝓝[>] b, b < u from self_mem_nhdsWithin).and
    (ht.eventually hp)).exists
  refine ⟨D,hD,fun y hy => le_antisymm (h.range _ (reciprocal_nonneg A F y)).2 ?_⟩
  have hd := hx'.trans hD
  rw [← hp']
  apply h.mono (inv_nonneg.mpr hd.le) (reciprocal_nonneg A F y)
  have hy' := ENNReal.toReal_pos (hpos y).ne' (hy.trans_lt ENNReal.ofReal_lt_top).ne
  simpa only [one_div,reciprocal] using one_div_le_one_div_of_le hy'
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hy).trans_eq (ENNReal.toReal_ofReal hd.le))

end Flows.Anosov.Visits

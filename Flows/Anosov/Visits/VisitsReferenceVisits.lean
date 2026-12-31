module

public import Flows.Anosov.Visits.VisitsMeasuredLabel

/-! # Positive visits at a reference label -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology NNReal
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F χ : M → ℝ} {K : ℝ≥0} {φ : ℝ → ℝ} {B H η a τ C : ℝ}
open Flow Transverse
variable {b : Chart M} {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ} {G : ℝ × ℝ → ℝ}
    {L : ℝ} [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ]

/-- Positivity with fixed plateau.
Keep the plateau unchanged when shrinking the support of the ordinary visit. -/
theorem AtLabel.positive (R : Heights A b) (h₀ : R.h = 0)
    (hb : InBox μ b m) (hd : Density m ν σ R.I R.J G a L)
    (hp : R.d ∈ (σ.restrict R.J).support) (ha : AtLabel R ν F)
    (h : Cutoff K φ) (hF : Framework.HolderControl F η B) (he : 0 < η)
    (hx : improper A F (disk b (R.a,R.d)) ≠ ∞)
    (hφ : ∀ᶠ u in 𝓝 (reciprocal A F (disk b (R.a,R.d))), φ u = 1) :
    ∀ χ : M → ℝ, Visit χ → (∀ᶠ p in 𝓝 (disk b (R.a,R.d)), 0 < χ p) →
      0 < ∫ y, visits A F χ φ y ∂μ := by
  obtain ⟨c,hc,ht⟩ := ha.pullbacks R h₀ hb hd hp (hF.continuous he)
  exact fun _ hχ hv => h.positive hF he hc hx hφ ht hχ hv

end Flows.Anosov.Visits

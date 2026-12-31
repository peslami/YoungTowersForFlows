module

public import Flows.Anosov.Visits.VisitsPositiveBelow

/-! # A sublevel set of large measure on pullbacks -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {x : M} {η C ν D : ℝ}

/-- Half of each sufficiently late pullback.
Choose the terminal scale before the measures and the bound on their fractional integrals. -/
theorem positive_arc (hF : Framework.HolderControl F η B) (he : 0 < η)
    (hν : 0 < ν) (hx : improper A F x ≠ ∞) (hd : (improper A F x).toReal < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : ℕ → Measure M) (K ρ : ℝ), 0 ≤ K → 0 < ρ →
      (∀ᶠ n in atTop, σ n univ = 1 ∧
        (∀ᵐ y ∂σ n, ∀ s ∈ Icc (0:ℝ) n,
          dist (A.act s y) (A.act s x) ≤ C*exp (-ν*(n-s))) ∧
        (∫⁻ y, (improper A F (A.act n y))^ρ ∂σ n) ≤ ENNReal.ofReal K) →
      ∀ᶠ n in atTop, ENNReal.ofReal (1/2) ≤ σ n {y | improper A F y ≤ ENNReal.ofReal D} := by
  obtain ⟨C,hC,h⟩ := arc_threshold hF he hν hx hd
  refine ⟨C,hC,?_⟩
  intro σ K ρ hK hρ hs
  filter_upwards [hs,h ((2*K+1)^ρ⁻¹) (by positivity)] with n hn ht
  refine half_below hn.1 hρ hK hn.2.2 (measurableSet_le (improper_measurable A (hF.continuous he)) measurable_const) ?_
  filter_upwards [hn.2.1] with y hy
  exact ht y hy

end Flows.Anosov.Visits

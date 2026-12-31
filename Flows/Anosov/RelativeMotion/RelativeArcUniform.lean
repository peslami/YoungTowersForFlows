module

public import Flows.Anosov.RelativeMotion.RelativeArcIntegrated

/-! # Circuit estimates on one disk -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {h : Reference A V}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {δ : ℝ}

/-- Uniform arc bound.
Choose a common constant over all admissible test intervals. -/
theorem Parameters.arc_control (P : Parameters A) (h : Reference A V)
    (hd : ∀ b : Flow.Chart M, Flow.Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hq : P.q ≤ exp (-δ))
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hn : (∫ p, Visits.signed (divergence h) δ true p ∂μ) < 0) :
    ∃ σ > 0, ∀ U ∈ P.s, ∀ r > 0, ∃ L > 0,
      ∀ R : TestArc P, R.U = U → R.s = 0 → Icc R.a R.b ⊆ ball R.y σ →
      (∀ x, ¬ R.ForwardWitness h δ x) →
      ∀ p ∈ R.J, ∀ q ∈ R.J, r ≤ q-p →
      ∀ u ∈ R.I, ∀ v ∈ R.I, u ≤ v →
      ∀ z ∈ R.J, ∀ t ∈ R.J, z < t →
      |(A.coefficients U.b).time u v z t| ≤ L * (t-z) := by
  obtain ⟨σ,hσ,hv⟩ := P.vanish_ae (V := V) (μ := μ) 0
  obtain ⟨G,l,_,_,hv'⟩ := hv h hd
  obtain ⟨B,hb,hb'⟩ := P.sides_bound
  refine ⟨σ,hσ,?_⟩
  intro U hU r hr
  obtain ⟨C,hC,hj⟩ := P.arc_series h U 0 P.positive.le P.decay hU
  let E := ENNReal.ofReal (2*B/(r * exp (-P.D)) * exp P.D) * volume (ball (0:ℝ) U.r) +
    ENNReal.ofReal ((exp P.D / exp (-P.D) + 1) * P.termBound G) * C
  refine ⟨E.toReal + 2*B + 1,by positivity,?_⟩
  intro R hR hs hi hw p hp' q hq' hpq u hu v hv huv z hz t ht hzt
  have hs' : |R.s| ≤ 0 := by simp [hs]
  have hw' := hv' δ hq hB hp he hμ hn R hs' hi hw
  have hd' := R.four hr hb (hb' _ R.chart) hC (hj R hR hs').1 hw' hp' hq' hpq hu hv huv hz ht hzt
  rw [hR] at hd'
  exact hd'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (sub_nonneg.mpr hzt.le))

end Flows.Anosov.Relative

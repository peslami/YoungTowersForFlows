module

public import Flows.Anosov.Scales.ScalesMoveWitness
public import Flows.Anosov.Scales.ScalesShortEstimates

/-! # Transport from a tracked stable interval -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {V : Volume M} {δ L x : ℝ}
    {R : TestArc P}

/-- Transport for a tracked witness.
Shorten the interval to fit the transport criterion. -/
theorem TrackedAt.carries (ht : TrackedAt R x) (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hw : R.ForwardWitness h δ x)
    (hc : ∃ ε > 0, ∀ W : TestArc P, Icc W.a W.b ⊆ ball W.y ε →
      ∀ y, W.ForwardWitness h δ y → Carries P h δ) :
    Carries P h δ := by
  obtain ⟨ε,hε,he⟩ := hc
  obtain ⟨S,_,_,_,ha,hb⟩ := ht.witness h hd hw hε
  exact he S ha x hb

/-- Witness estimates without a length cutoff.
Shorten the two tracked intervals before applying the estimates. -/
theorem WitnessEstimates.tracked (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hw : WitnessEstimates P P' h L δ) :
    ∃ a > 0, TracksCores P L a ∧
    ∀ W : TestArc P, ∀ x, TrackedAt W x → W.ForwardWitness h δ x →
    ∀ W' : TestArc P', ∀ x', TrackedAt W' x' → W'.ForwardWitness (reverse_reference h) δ x' →
    ∀ l > 0, ∀ l' > 0, ∀ m > 0, ∀ B ≥ 0, ∀ T : ℝ,
    ∃ b > 0, ∃ r > 0, ∃ C > 0, ∃ c > 0,
      (∀ᶠ n : ℕ in atTop, ∀ Q : Band P n l,
        Q.Short a → l' ≤ Q.d-Q.c → Q.bothEnds h B δ T →
        ∃ R : Band P' n l', Paired Q R ∧
        ∀ p ∈ Icc Q.c Q.d, ∀ q ∈ Icc Q.c Q.d, m ≤ q-p →
        ∃ i j k t : ℝ,
          Icc i (i+r) ⊆ Icc R.c R.d ∧ Icc j (j+r) ⊆ Icc R.c R.d ∧
          Icc k (k+r) ⊆ Icc p q ∧ Icc t (t+r) ⊆ Icc p q ∧
          ∀ v ∈ Icc i (i+r), ∀ w ∈ Icc j (j+r), ∀ y ∈ Icc k (k+r), ∀ u ∈ Icc t (t+r),
            b*Q.omega ≤ |circuit Q R v w y u|) ∧
      ∀ n k (Q : Band P n l) (D : Band P (n+k) l), Within Q D →
        Q.Short a → D.Short a → l' ≤ Q.d-Q.c → Q.bothEnds h B δ T →
        C⁻¹ * exp (-(C*k)) * Q.omega ≤ D.omega ∧
        D.omega ≤ C * exp (-(c*k)) * Q.omega := by
  obtain ⟨σ,hσ,a,ha,ht,hg⟩ := hw
  refine ⟨a,ha,ht,?_⟩
  intro W x hx hy W' x' hx' hy'
  obtain ⟨S,_,_,_,h₁,h₂⟩ := hx.witness h hd hy hσ
  obtain ⟨T,_,_,_,h₃,h₄⟩ := hx'.witness (reverse_reference h) hd hy' hσ
  exact hg S h₁ x h₂ T h₃ x' h₄

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ]

/-- Transport for the given atlas.
Use the measured atlas and admissible mean regime. -/
theorem carry_tracked (ht : TrackedAt R x) (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hm : Regime (∫ p, divergence h p ∂μ) δ) (hq : P.q * exp (2*δ) < 1)
    (hw : R.ForwardWitness h δ x) : Carries P h δ := by
  exact ht.carries h hd hw (carry_witness P h hd hB hp he hμ hm hq)

end Flows.Anosov.Scales

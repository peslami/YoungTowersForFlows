module

public import Flows.Anosov.Scales.ScalesCarries

/-! # A test in an arbitrary disk -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {m n : ℕ} {l l' H K i j a b x y : ℝ} {J : Set ℝ}
    {D : Band P m l} {Q : Band P n l'}
open MeasureTheory Visits
open scoped ENNReal
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ] {V : Volume M} {δ : ℝ}

/-- For Lemma 14.1. Transport of a witness.
Use a fixed cutoff for the recurrent points and uniform estimates for the composed passages. -/
theorem carrytest (P : Parameters A) (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hδ : 0 ≤ δ) (hq : P.q * exp (2*δ) < 1)
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ)
    (hμ : μ univ = 1)
    (hn : (∫ p, Visits.signed (divergence h) δ true p ∂μ) < 0) :
    ∃ σ > 0, ∀ R : TestArc P, Icc R.a R.b ⊆ ball R.y σ →
      ∀ x, R.ForwardWitness h δ x → Carries P h δ := by
  obtain ⟨a,ha,hw⟩ := witness_circuit (V := V) P
  obtain ⟨b,hb,hc⟩ := carries_of_labels (h := h) (δ := δ) P
  obtain ⟨h₁,h₂⟩ := divergence_regular h hd
  let B := fun U (hU : U ∈ P.s) => (hB U hU).some
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro R hr x hx
  obtain ⟨C,hC,hg⟩ := measured_recurrent B hp he hμ h hd hn hx.2.1
  have hL := near_labels hx.1 hδ hC hg
  obtain ⟨z,hz,t,ht,_,p,hp',q,hq',_,c,hc',hf⟩ :=
    hw h h₁ h₂.continuous δ hδ hq R (hr.trans (ball_subset_ball (min_le_left _ _))) x hx
  exact hc R (hr.trans (ball_subset_ball (min_le_right _ _))) x C _ hC hL
    z hz t ht p hp' q hq' c hc' hf

end Flows.Anosov.Scales

module

public import Flows.Anosov.RelativeMotion.RelativeSRBIdentity
public import Flows.Anosov.RelativeMotion.RelativeCriterion
public import Flows.Anosov.Visits.RelativeReverse
public import Flows.Anosov.Visits.VisitsDivergenceHolder

/-! # Rigidity in the absence of a witness -/

@[expose] public section
open Set Metric Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Relative
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {ν : Measure M} {δ ε : ℝ}

/-- Backward witness.
Require zero mean divergence and use the same volume and discount after reversing time. -/
def BackwardWitness (μ : Measure M) (h : Reference A V) (g : Reference A.backward V)
    {P : Parameters A.backward} (R : TestArc P) (δ x : ℝ) :=
  (∫ p, divergence h p ∂μ) = 0 ∧ R.ForwardWitness g δ x

/-- For Lemma 13.6. Forward rigidity.
Apply local domination and the transverse lower bound in either admissible mean regime. -/
theorem Parameters.rigidity (P : Parameters A) (h : Reference A V)
    (hd : ∀ b : Flow.Chart M, Flow.Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hJ : ¬ A.JointlyIntegrable) (hq : P.q * exp (2*δ) < 1)
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hm : Regime (∫ p, divergence h p ∂μ) δ)
    (hε : 0 < ε)
    (hw : ∀ R : TestArc P, R.s = 0 → Icc R.a R.b ⊆ ball R.y ε →
      ∀ x, ¬ R.ForwardWitness h δ x)
    (B : ∀ U ∈ P.s, MeasuredBox ν U)
    (hv : ∀ t, MeasurePreserving (A.act t) ν ν) (her : Visits.Ergodic A ν)
    (hs : SRBLower P (fun U hU => (B U hU).m)) : SRBIdentity P B := by
  let := A.compact
  have hi : Integrable (divergence h) μ :=
    (divergence_regular h hd).2.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hn := signed_negative hμ hi hm true (.inl rfl)
  have hδ : 0 ≤ δ := hm.elim (fun e => e.2.ge) (fun e => e.2.le)
  obtain ⟨η,L,hη,hL,ha⟩ := P.dominated h hd (discount_le hδ hq) hB hp he hμ hn hε hw
    (fun U hU => (B U hU).m) (fun U hU => (B U hU).inside) hv hs
  exact ha.srb_identity hL.le hη h hv her hJ

/-- Backward rigidity.
Use the zero mean condition and reverse the divergence. -/
theorem Parameters.rigidity_backward (P : Parameters A.backward)
    (h : Reference A V) (g : Reference A.backward V)
    (hd : ∀ b : Flow.Chart M, Flow.Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hJ : ¬ A.backward.JointlyIntegrable) (hq : P.q * exp (2*δ) < 1) (hδ : 0 < δ)
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Visits.Ergodic A.backward μ) (hμ : μ univ = 1)
    (hm : (∫ p, divergence h p ∂μ) = 0)
    (hε : 0 < ε)
    (hw : ∀ R : TestArc P, R.s = 0 → Icc R.a R.b ⊆ ball R.y ε →
      ∀ x, ¬ BackwardWitness μ h g R δ x)
    (B : ∀ U ∈ P.s, MeasuredBox ν U)
    (hv : ∀ t, MeasurePreserving (A.act t) ν ν) (her : Visits.Ergodic A.backward ν)
    (hs : SRBLower P (fun U hU => (B U hU).m)) : SRBIdentity P B := by
  have hn : (∫ p, divergence g p ∂μ) = 0 := by rw [backward_mean h g,hm,neg_zero]
  exact P.rigidity g hd hJ hq hB (fun t => hp (-t)) he hμ (.inr ⟨hn,hδ⟩) hε
    (fun R hs hr x hx => hw R hs hr x ⟨hm,hx⟩) B (fun t => hv (-t)) her hs

end Flows.Anosov.Relative

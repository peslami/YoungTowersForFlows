module

public import Flows.Anosov.Records.RecordsWitnesses
public import Flows.Anosov.Scales.ScalesAbsence

/-! # Displacement alternatives for a prescribed atlas -/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {V : Volume M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ] {L r : ℝ}

/-- Displacement cases.
Choose the discount before distinguishing the witness cases. -/
theorem displacement_cases (hs : Exchanged P P') (hn : Narrow P.s L)
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hm : (∫ x, divergence v x ∂μ) ≤ 0) (hr : 0 < r)
    (hj : ¬ A.JointlyIntegrable) (hc : VerticalComparison P) (hc' : HorizontalComparison P) :
    ∃ δ < r, Regime (∫ x, divergence v x ∂μ) δ ∧
      ((∀ B : ∀ U ∈ P'.s, MeasuredBox μ U, OrdinaryDisplacements P' B) ∨
       (∀ B : ∀ U ∈ P.s, MeasuredBox μ U, OrdinaryDisplacements P B) ∨
       (∀ B : ∀ U ∈ P.s, MeasuredBox μ U, CutoffDisplacements v δ L P B)) := by
  obtain ⟨δ,hδ,hreg,hq,hq'⟩ := choose_discount P P' hm hr
  refine ⟨δ,hδ,hreg,?_⟩
  by_cases hf : NoWitness P v δ
  · exact .inl (hf.reverse_displacements hd hB hp he hμ hreg hq hj hc hs)
  by_cases hg : (∫ x, divergence v x ∂μ) = 0 ∧ 0 < δ ∧ NoWitness P' (reverse_reference v) δ
  · exact .inr (.inl (hg.2.2.forward_displacements hd hB hp he hμ hg.1 hg.2.1 hq' hj hc' hs))
  exact .inr (.inr (fun B => ((witness_cases hs hn B hp he hμ v hd hreg hq hq').resolve_left
    hf).resolve_left hg))

end Flows.Anosov.Scales

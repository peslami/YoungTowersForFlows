module

public import Flows.Anosov.Records.ScalesLocalDirection
public import Flows.Anosov.Scales.ScalesShortEstimates
public import Flows.Anosov.Scales.ScalesOneEndDirection
public import Flows.Anosov.Visits.PassageSmoothVolume

/-! # Circuit estimates in the chosen direction -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {V : Volume M} [MeasurableSpace M] [BorelSpace M]
    {μ ν σ : Measure M} [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ] {r L : ℝ}

/-- Circuit estimates.
Record the geometric alternatives for a fixed direction. -/
def CircuitEstimates (μ : Measure M) (v : Reference A V) (r : ℝ) :=
  ∃ (P : Parameters A) (P' : Parameters A.backward) (L : ℝ),
    AtlasData P μ L ∧ AtlasData P' μ L ∧ Exchanged P P' ∧
    ∃ δ < r, Regime (∫ x, divergence v x ∂μ) δ ∧
      P.q * exp (2*δ) < 1 ∧ P'.q * exp (2*δ) < 1 ∧
      (∃ ε > 0, ∀ W : TestArc P, Icc W.a W.b ⊆ ball W.y ε →
        ∀ x, W.ForwardWitness v δ x → Carries P v δ) ∧
      (((∫ x, divergence v x ∂μ) < 0 ∨ NoWitness P v δ ∨
          NoWitness P' (reverse_reference v) δ) →
        OrdinaryFirst P' μ ∨ OrdinaryFirst P μ ∨
          ((∫ x, divergence v x ∂μ) < 0 ∧ δ = 0 ∧ CutoffFirst P μ v)) ∧
      SignedEstimate P P' v L δ ∧
      ((∫ x, divergence v x ∂μ) = 0 → WitnessEstimates P P' v L δ)

/-- For Lemma 14.2. Estimates on a measured atlas.
Use the ordinary or corrected case on the chosen boxes. -/
theorem atlas_estimates (d : AtlasData P μ L) (v : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hm : (∫ x, divergence v x ∂μ) ≤ 0) (hr : 0 < r) (hj : ¬ A.JointlyIntegrable) :
    CircuitEstimates μ v r := by
  obtain ⟨η,hη,h₁,hD⟩ := d.regular
  obtain ⟨P',hs⟩ := exchange_parameters (P := P) hη h₁ hD
  obtain ⟨δ,hδ,hm',hq,hq'⟩ := choose_discount P P' hm hr
  refine ⟨P,P',L,d,d.reverse hs,hs,δ,hδ,hm',hq,hq',
    carry_witness P v hd d.measured hp he hμ hm' hq,
    first_cases hs d.measured hp he hμ v hd hm' hq hq' hj d.vertical d.horizontal,
    short_main_term d.narrow hs v hq hq',?_⟩
  intro hz
  have hpos := (hm'.resolve_left (fun h => hz.not_lt h.1)).2
  exact short_witness_scales d.narrow hs v hd d.measured hp he hμ hz hpos hq hq'

/-- Local estimates.
Select a smooth reference and determine the direction of time. -/
theorem local_estimates (h : LocalData A μ ν σ)
    (hn : ∀ t, MeasurePreserving (A.act t) ν ν) (en : Visits.Ergodic A ν)
    (hs : ∀ t, MeasurePreserving (A.act t) σ σ) (es : Visits.Ergodic A σ)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (ho : A.Oriented) (hj : ¬ A.JointlyIntegrable) (hr : 0 < r) :
    ∃ (V : Volume M) (v : Reference A V), SmoothVolume.Smooth V ∧
      (∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target) ∧
      (CircuitEstimates μ v r ∨ CircuitEstimates μ (reverse_reference v) r) := by
  obtain ⟨V,v,hV,hd,_⟩ := preferred_reference ho
  obtain ⟨P,L,d,_⟩ := local_atlas h hn en hs es (fun _ => 1) (fun _ => 1)
    (fun _ _ _ => one_pos) (fun _ _ _ => one_pos)
  refine ⟨V,v,hV,hd,?_⟩
  rcases mean_direction v μ with hm|hm
  · exact .inl (atlas_estimates d v hd hp he hμ hm hr hj)
  obtain ⟨η,hη,h₁,hD⟩ := d.regular
  obtain ⟨P',hf⟩ := exchange_parameters (P := P) hη h₁ hD
  exact .inr (atlas_estimates (d.reverse hf) (reverse_reference v) hd (fun t => hp (-t))
    (backward_ergodic he) hμ hm.le hr (mt (joint_backward A).mp hj))

end Flows.Anosov.Scales

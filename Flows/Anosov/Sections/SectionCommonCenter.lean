module

public import Flows.Anosov.Sections.SectionCenters
public import Flows.Anosov.Records.ScalesMarkedLocal

/-! # A common center for both time directions -/

@[expose] public section
open scoped ENNReal
open Set Filter MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow Transverse Visits Passage Relative Metric Scales
open Manifold
open scoped NNReal Topology
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}

namespace Scales


open Records
variable [Measure.IsOpenPosMeasure μ] {V : Volume M} {P : Parameters A}

/-- One center for both signs.
A preliminary cover supplies the two families of product charts.
The marked cover may be chosen after the center. -/
theorem common_center (d : AtlasData P μ L) (v : Reference A V)
    (hd : ∀ W : Chart M, Flow.Normal.Smooth W → ContDiffOn ℝ 2 (chartDensity V W) W.target)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1) :
    ∃ p, Center μ v p ∧ Center μ (reverse_reference v) p := by
  obtain ⟨η,hη,hη',hD⟩ := d.regular
  obtain ⟨P',h⟩ := exchange_parameters (P := P) hη hη' hD
  have hf := centers_ae v hd hp he hμ
    (covered_product (P := P) fun U hU => (d.measured U hU).some)
  have hg := centers_ae (reverse_reference v) hd (fun t => hp (-t)) (backward_ergodic he) hμ
    (covered_product (P := P') fun U hU => ((d.reverse h).measured U hU).some)
  have : NeZero μ := ⟨fun hz => by simp [hz] at hμ⟩
  exact (hf.and hg).exists

/-- Arbitrarily small first-return rectangles.
Both intervals surround the center. The disk and the direction
are fixed before the radius is prescribed. -/
def SmallStars (A : Flow M) (μ : Measure M) :=
  ∃ U : Passage.Box A, ∀ e : ℝ, 0 < e →
    ∃ Q : PlaqueDomain U, Q.origins.I ⊆ ball (0:ℝ) e ∧ Q.origins.J ⊆ ball (0:ℝ) e ∧
      0 ∈ interior Q.origins.I ∧ 0 ∈ interior Q.origins.J ∧ Q.FirstReturnStar μ 1

/-- First-return structures in the selected direction. -/
theorem MarkedDirectional.stars {v : Reference A V} {p : M} {σ : Chart M → ℝ}
    (h : MarkedDirectional μ v L r σ p) (hc : Center μ v p)
    (hd : ∀ W : Chart M, Flow.Normal.Smooth W → ContDiffOn ℝ 2 (chartDensity V W) W.target)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hw : ∀ U : Passage.Box A, 2*U.r < σ U.b →
      ∃ (B : MeasuredBox μ U) (β : ℝ), 0 < β ∧ Weight (labels U ×ˢ labels U) β B.H) :
    SmallStars A μ := by
  obtain ⟨P,d,⟨U,hU,hL,hz⟩,hs,ho⟩ := h
  choose B β hβ hB using fun W hW => hw W (hs W hW)
  rw [← hz] at hc
  refine ⟨U,fun e he' => ?_⟩
  rcases ho with ho|⟨δ,_,hm,hcut⟩
  · exact PlaqueDomain.ordinary_star B hU hc.1 (hB U hU) (hβ U hU) hp he hμ (ho B) he'
  exact PlaqueDomain.cutoff_star B hU hc.1 (hB U hU) (hβ U hU) hp he hμ v hd hm
    (hcut B) hL (hc.2 δ hm) he'

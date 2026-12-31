module

public import Flows.Anosov.Sections.SectionRates
public import Flows.Anosov.Equilibrium.AppendixWeightedBoxes
public import Flows.Anosov.Equilibrium.AppendixPlaqueData
public import Flows.Anosov.Visits.PassageReference
public import Flows.Anosov.Plante.PlanteCriterionFinal

/-! # First returns and mixing from the transverse products -/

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

open Equilibrium Flow.Normal
variable {φ : M → ℝ} {pressure : ℝ} {ν σ : Measure M}

/-- Selection from local products.
Fix a common center before constructing the marked atlas. The
selected direction and disk then work at every sufficiently small scale. -/
theorem stars_of_products (ho : A.Oriented) (ht : A.TopMixing)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hn : ∀ t, MeasurePreserving (A.act t) ν ν) (en : Visits.Ergodic A ν)
    (hs : ∀ t, MeasurePreserving (A.act t) σ σ) (es : Visits.Ergodic A σ)
    (h : LocalData A μ ν σ)
    (hφ : LocalProducts A μ φ pressure (fun _ _ _ => True)) :
    SmallStars A μ ∨ SmallStars A.backward μ := by
  obtain ⟨V,v,hd⟩ := smooth_reference ho
  obtain ⟨ρ,ρ',hρ,hρ',hw,hw'⟩ := hφ.weighted_boxes hp
  obtain ⟨P,L,d,_⟩ := local_atlas h hn en hs es ρ ρ' hρ hρ'
  obtain ⟨p,hc,hc'⟩ := common_center d v hd hp he hμ
  obtain ⟨_,_,h₁|h₂⟩ := local_marked_direction h p hn en hs es ρ ρ' hρ hρ' hp he hμ
    v hd one_pos ht.not_joint
  · exact .inl (h₁.stars hc hd hp he hμ hw)
  exact .inr (h₂.stars hc' hd (fun t => hp (-t)) (backward_ergodic he) hμ hw')

/-- From the three plaque formulas.
Both geometric potentials use pressure zero. -/
theorem from_plaques [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (ho : A.Oriented) (ht : A.TopMixing)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hn : ∀ t, MeasurePreserving (A.act t) ν ν) (en : Visits.Ergodic A ν)
    (hs : ∀ t, MeasurePreserving (A.act t) σ σ) (es : Visits.Ergodic A σ)
    {α K : ℝ} (hφ : HolderControl φ α K) (hα : 0 < α ∧ α ≤ 1)
    (h : PlaqueFormula A μ φ pressure)
    (h₁ : PlaqueFormula A ν (potential A) 0)
    (h₂ : PlaqueFormula A σ (potential A.backward) 0) :
    (SmallStars A μ ∨ SmallStars A.backward μ) ∧ Rates A μ ∧ Rates A.backward μ := by
  have d := h.localData h₁ h₂ hp hn hs hφ hα
  have h' : LocalProducts A μ φ pressure (fun _ _ _ => True) :=
    h.localProducts hφ hα (fun _ _ _ _ _ => trivial)
  have result := stars_of_products ho ht hp he hμ hn en hs es d h'
  exact ⟨result,rates_both hp result⟩

module

public import Flows.Anosov.Sections.MetricConclusionsStars
public import Flows.Anosov.Arcs.ArcConclusions

/-! # Equidistribution on original-metric strong arc atlases -/

@[expose] public section
open Set Filter Real MeasureTheory Flows.Framework
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Flow
open Scales Equilibrium
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    [BorelSpace M] {A : Flow M} {μ ν σ : Measure M} {φ : M → ℝ} {P : ℝ}
open Flows.Anosov.Flow.Normal Arcs

namespace AdaptedMetric

/-- Strong arcs in the original metric.
The transferred plaque measures supply the two finite atlases before
the supports and exponents are chosen. The constants are common to
both directions of time and all stable labels in the selected boxes. -/
theorem arcs (G : A.AdaptedMetric)
    (ho : A.Oriented) (ht : A.TopMixing) (he : A.Equilibrium φ μ)
    (hn : A.Invariant ν) (hs : A.Invariant σ)
    (h : @PlaqueFormula M G.space _ _ G.model μ φ P)
    (h₁ : @PlaqueFormula M G.space _ _ G.model ν (@potential M G.space _ G.model) 0)
    (h₂ : @PlaqueFormula M G.space _ _ G.model σ
      (@potential M G.space _ (@Flow.backward M G.space _ G.model)) 0) :
    ∃ (s : Finset (Box A.borelFlow)) (t : Finset (Box A.backward.borelFlow)),
      Covers A μ s ∧ Covers A.backward μ t ∧
      ∀ (I : ∀ i : s, Inner i.val) (J : ∀ j : t, Inner j.val),
      ∀ γ α : ℝ, γ ∈ Ioc (0 : ℝ) 1 → α ∈ Ioc (0 : ℝ) 1 →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        (∀ i : s, AtRate A.borelFlow μ (withInner i.val (I i)).toFamily γ α C c) ∧
        ∀ j : t, AtRate A.backward.borelFlow μ (withInner j.val (J j)).toFamily γ α C c := by
  let _ : IsFiniteMeasure μ := ⟨he.2.1.1.trans_lt ENNReal.one_lt_top⟩
  have H := G.local_products (@three_products M G.space _ _ G.model μ ν σ φ P
    ((G.equilibrium_iff φ μ).mpr he) h h₁ h₂).1
  obtain ⟨ρ,ρ',hr,hr',g,g'⟩ := H.weighted_boxes he.2.1.2
  exact measured_arcs ⟨ρ,hr,g⟩ ⟨ρ',hr',g'⟩ he.2.1.1 he.2.1.2
    (G.conclusions ho ht he hn hs h h₁ h₂).2.1

end AdaptedMetric
end Flows.Anosov.Flow

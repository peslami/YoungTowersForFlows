module

public import Flows.Anosov.Sections.MetricConclusionsProducts

/-! # Small rectangles and mixing for the original flow -/

@[expose] public section
open Set Filter Real MeasureTheory Flows.Framework
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Flow
open Scales Equilibrium
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    [BorelSpace M] {A : Flow M} {μ ν σ : Measure M} {φ : M → ℝ} {P : ℝ}
open Flows.Anosov.Flow.Normal

omit [BorelSpace M] in

/-- The two geometric coordinate measures.
Record length comparison on the appropriate projected factor before
changing metric. The two geometric potentials may then be retained
as ordinary Hölder functions. -/
theorem three_products (he : A.Equilibrium φ μ) (h : PlaqueFormula A μ φ P)
    (h₁ : PlaqueFormula A ν (potential A) 0)
    (h₂ : PlaqueFormula A σ (potential A.backward) 0) :
    LocalProducts A μ φ P (fun _ _ _ => True) ∧
    ∃ f g, LocalProducts A ν f 0 (fun η _ => LengthBounds η) ∧
      LocalProducts A σ g 0 (fun _ η => LengthBounds η) := by
  obtain ⟨α,K,ha,ha',hf⟩ := he.1
  obtain ⟨_,_,hu,hg⟩ := potential_holder A
  obtain ⟨_,_,hv,hf'⟩ := potential_holder A.backward
  exact ⟨h.localProducts hf ⟨ha,ha'⟩ (fun _ _ _ _ _ => trivial),potential A,potential A.backward,
    h₁.localProducts hg hu (fun _ _ _ k _ => k rfl rfl),
    h₂.localProducts hf' hv (fun _ _ _ _ k => k rfl rfl)⟩

namespace AdaptedMetric

/-- First-return rectangles in the original metric.
Select the direction and the section using the transferred products.
The two geometric measures retain their respective length comparisons.
The original return clocks and the displacement are read in the original charts. -/
theorem conclusions (G : A.AdaptedMetric)
    (ho : A.Oriented) (ht : A.TopMixing) (he : A.Equilibrium φ μ)
    (hn : A.Invariant ν) (hs : A.Invariant σ)
    (h : @PlaqueFormula M G.space _ _ G.model μ φ P)
    (h₁ : @PlaqueFormula M G.space _ _ G.model ν (@potential M G.space _ G.model) 0)
    (h₂ : @PlaqueFormula M G.space _ _ G.model σ
      (@potential M G.space _ (@Flow.backward M G.space _ G.model)) 0) :
    (SmallStars A μ ∨ SmallStars A.backward μ) ∧ Rates A μ ∧ Rates A.backward μ := by
  let _ : IsFiniteMeasure μ := ⟨he.2.1.1.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure ν := ⟨hn.1.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure σ := ⟨hs.1.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨h₀,f,g,hf,hg⟩ := @three_products M G.space _ _ G.model μ ν σ φ P
    ((G.equilibrium_iff φ μ).mpr he) h h₁ h₂
  have H := G.local_products h₀
  have H₁ := G.local_products hf
  have H₂ := G.local_products hg
  let _ := H.full_support he.2.1.2
  have d := measured_atlas he.2.1.2 hn.2 hs.2 H H₁ H₂
  have S := stars_of_products ho ht he.2.1.2 (H.ergodic he.2.1) he.2.1.1
    hn.2 (H₁.ergodic hn) hs.2 (H₂.ergodic hs) d H
  exact ⟨S,rates_both he.2.1.2 S⟩

end AdaptedMetric
end Flows.Anosov.Flow

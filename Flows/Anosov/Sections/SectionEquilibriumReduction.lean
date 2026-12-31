module

public import Flows.Anosov.Sections.SectionInvariantMultiple

/-! # The Anosov application under the three plaque identities -/

@[expose] public section
open Set Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flow Flow.Normal Relative Transverse Passage Visits Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ ν σ : Measure M}
    {φ : M → ℝ} {P : ℝ} {L : Measure ℝ → Measure ℝ → Set ℝ → Prop}

/-- Ergodicity from a local plaque formula. -/
theorem LocalProducts.ergodic (h : LocalProducts A μ φ P L) (hp : A.Invariant μ) :
    Visits.Ergodic A μ := by
  have : IsFiniteMeasure μ := ⟨by rw [hp.1]; exact ENNReal.one_lt_top⟩
  have := h.full_support hp.2
  apply ergodic_of_products hp.2 hp.1
  intro p
  obtain ⟨ρ,hρ,hw⟩ := h.weighted hp.2
  obtain ⟨η,he,he',hu,hs⟩ := Normal.regular_lines A
  obtain ⟨U,hz,hr,_⟩ := marked_box p he he' hu hs ρ hρ
  obtain ⟨B,_⟩ := hw U hr
  have h₀ : (0:Coordinates) ∈ U.b.target :=
    U.outer (mem_closedBall_self (by linarith [U.pos]))
  rw [← hz]
  refine ⟨B.product ⟨U.b.map_target h₀,?_⟩⟩
  change U.b (U.b.symm 0) ∈ ball 0 U.r
  rw [U.b.right_inv h₀]
  exact mem_ball_self U.pos

/-- Equilibrium reduction.
The plaque identities are required for the given equilibrium measure
and for the two invariant geometric measures at pressure zero. -/
theorem PlaqueFormula.conclusions (ho : A.Oriented) (ht : A.TopMixing)
    (he : A.Equilibrium φ μ) (hn : A.Invariant ν) (hs : A.Invariant σ)
    (h : PlaqueFormula A μ φ P)
    (h₁ : PlaqueFormula A ν (potential A) 0)
    (h₂ : PlaqueFormula A σ (potential A.backward) 0) :
    (SmallStars A μ ∨ SmallStars A.backward μ) ∧ Rates A μ ∧ Rates A.backward μ := by
  have : IsFiniteMeasure μ := ⟨by rw [he.2.1.1]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure ν := ⟨by rw [hn.1]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure σ := ⟨by rw [hs.1]; exact ENNReal.one_lt_top⟩
  obtain ⟨α,K,ha,ha',hf⟩ := he.1
  have h' : LocalProducts A μ φ P (fun _ _ _ => True) :=
    h.localProducts hf ⟨ha,ha'⟩ (fun _ _ _ _ _ => trivial)
  have := h'.full_support he.2.1.2
  obtain ⟨_,_,hu,hg⟩ := potential_holder A
  obtain ⟨_,_,hv,hf'⟩ := potential_holder A.backward
  have h₁' : LocalProducts A ν (potential A) 0 (fun _ _ _ => True) :=
    h₁.localProducts hg hu (fun _ _ _ _ _ => trivial)
  have h₂' : LocalProducts A σ (potential A.backward) 0 (fun _ _ _ => True) :=
    h₂.localProducts hf' hv (fun _ _ _ _ _ => trivial)
  exact from_plaques ho ht he.2.1.2 (h'.ergodic he.2.1) he.2.1.1 hn.2
    (h₁'.ergodic hn) hs.2 (h₂'.ergodic hs) hf ⟨ha,ha'⟩ h h₁ h₂

end Flows.Anosov.Equilibrium

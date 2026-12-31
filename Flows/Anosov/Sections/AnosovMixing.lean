module

public import Flows.Anosov.Pressure.PlaqueEquilibrium
public import Flows.Anosov.Arcs.MetricConclusionsArcs
public import Flows.Anosov.Orientation.OrientationReduction

/-! # First returns, equidistribution and exponential mixing -/

@[expose] public section
open Set Filter Real MeasureTheory Flows.Framework
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Flow
open Scales Equilibrium Arcs
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a P : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Forward passages.
Use a nonnegative time beyond the mixing threshold. -/
theorem TopMixing.transitive (ht : A.TopMixing) : A.Transitive := by
  intro U V hu hU hv hV
  obtain ⟨T,hT⟩ := ht U V hu hU hv hV
  exact ⟨max T 0,le_max_right _ _,hT _ (le_max_left _ _)⟩

/-- Theorem 16.3 (Return structures and exponential mixing).
The direction of the return construction is fixed before the diameter
is chosen. Both correlation estimates use the given metric and measure. -/
theorem return_structures (ho : A.Oriented) (ht : A.TopMixing) (he : A.Equilibrium φ μ) :
    (SmallStars A μ ∨ SmallStars A.backward μ) ∧ Rates A μ ∧ Rates A.backward μ := by
  obtain ⟨G⟩ := A.adapted_metric
  obtain ⟨P,ν,σ,_,hn,hs,h,h₁,h₂⟩ := @three_plaques M G.space _ G.model φ G.a _ _ μ ht.transitive G.pos
    (fun t ht x => (G.multipliers t ht x).1) (fun t ht x => (G.multipliers t ht x).2)
    ((G.equilibrium_iff φ μ).mpr he)
  exact G.conclusions ho ht he hn hs h h₁ h₂

/-- Corollary 16.4 (Strong arc estimates on finite covers).
Choose the two covers before choosing inner intervals or exponents.
The resulting constants are uniform over both covers. -/
theorem strong_arc_covers (ho : A.Oriented) (ht : A.TopMixing) (he : A.Equilibrium φ μ) :
    ∃ (s : Finset (Box A.borelFlow)) (t : Finset (Box A.backward.borelFlow)),
      Covers A μ s ∧ Covers A.backward μ t ∧
      ∀ (I : ∀ i : s, Inner i.val) (J : ∀ j : t, Inner j.val),
      ∀ γ α : ℝ, γ ∈ Ioc (0 : ℝ) 1 → α ∈ Ioc (0 : ℝ) 1 →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        (∀ i : s, AtRate A.borelFlow μ (withInner i.val (I i)).toFamily γ α C c) ∧
        ∀ j : t, AtRate A.backward.borelFlow μ (withInner j.val (J j)).toFamily γ α C c := by
  obtain ⟨G⟩ := A.adapted_metric
  obtain ⟨P,ν,σ,_,hn,hs,h,h₁,h₂⟩ := @three_plaques M G.space _ G.model φ G.a _ _ μ ht.transitive G.pos
    (fun t ht x => (G.multipliers t ht x).1) (fun t ht x => (G.multipliers t ht x).2)
    ((G.equilibrium_iff φ μ).mpr he)
  exact G.arcs ho ht he hn hs h h₁ h₂

/-- For Theorem B. Exponential mixing without orientability.
Lift to the orientation cover when needed and descend both estimates. -/
theorem TopMixing.exponential (ht : A.TopMixing) (he : A.Equilibrium φ μ) :
    A.ExponentialMixing μ ℝ ∧ A.ExponentialMixing μ ℂ := by
  by_cases ho : A.Oriented
  · exact rates_mixing (return_structures ho ht he).2.1
  obtain ⟨N,d,e,m,b,B,p,ν,hB,_,_,ht',_,he',_,_,_,hd⟩ := orientation_cover ho ht he
  have h := rates_mixing (return_structures hB ht' he').2.1
  exact ⟨hd ℝ h.1,hd ℂ h.2⟩

end Flows.Anosov.Flow

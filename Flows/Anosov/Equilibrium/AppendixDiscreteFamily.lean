module

public import Flows.Anosov.Equilibrium.AppendixUniformChord
public import Flows.Anosov.Equilibrium.AppendixLabelChart

/-! # Continuous leaf measures from two discrete plaque estimates -/

@[expose] public section
open Set Metric Real MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flow LeafDistance Relative Visits Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {a P α K : ℝ}

/-- Discrete covering estimates.
Require the two masses on the time-one plaques at the indicated auxiliary radii.
The inner and outer inclusions are in the original arclength parameter. -/
def DiscreteEstimates (A : Flow M) (a : ℝ) (φ : M → ℝ) (P δ L r : ℝ) :=
  ∃ (d' : M → M → ℝ) (J τ : ℝ) (c B : ℝ≥0∞),
    ComparableMetric d' J ∧ 0 < τ ∧ 0 < c ∧ B ≠ ⊤ ∧
    ∀ D : LeafDistance A ℝ a, D.UnitLine → ∃ V,
      (∀ p q, dist p q < τ → q ∈ V p) ∧
      (∀ p q, q ∈ V p → dist p q < δ) ∧ D.DiscreteBounds V d' φ P r L J c B

/-- Conformal family from discrete masses.
Choose the geometric scales independently of the potential. Keep the prescribed covering
radius and every unit speed arclength line in the resulting family. -/
theorem discrete_family (A : Flow M) {a : ℝ} (ha : 0 < a)
    (he : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t)) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ (φ : M → ℝ) (α K P r : ℝ),
      HolderControl φ α K → 0 < α → 0 < r → r < δ → DiscreteEstimates A a φ P δ L r →
      ∃ F : PlaqueFamily A φ P, F.a = a ∧ F.r = r ∧
        F.C = {D : LeafDistance A ℝ F.a | D.UnitLine} := by
  obtain ⟨δ,hδ,hc⟩ := line_chord (a := a) A
  obtain ⟨L,hL,hs⟩ := line_step (a := a) A
  refine ⟨δ,L,hδ,hL,?_⟩
  rintro φ α K P r hφ hα hr hrd ⟨d',J,τ,c,B,hd,hτ,hc',hB,g⟩
  let C := {D : LeafDistance A ℝ a | D.UnitLine}
  have h (D : LeafDistance A ℝ a) (hD : D ∈ C) :
      ∃ V, D.Plaques V τ δ L ∧ D.DiscreteBounds V d' φ P r L J c B := by
    obtain ⟨V,hi,ho,hm⟩ := g D hD
    exact ⟨V,⟨hi,ho,fun k => hs D hD k,fun k => hc D hD k⟩,hm⟩
  obtain ⟨c',hm⟩ := mass_bounds hφ hα ha hd hL hr hrd hτ hc' hB h
  exact ⟨⟨a,ha,C,r,δ,τ,c',B,hr,hτ,translated_lines he,
    fun D hD => UnitLine.arc hD ha,hm⟩,rfl,rfl,rfl⟩

end Flows.Anosov.Equilibrium

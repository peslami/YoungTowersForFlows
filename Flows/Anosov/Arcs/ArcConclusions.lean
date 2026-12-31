module

public import Flows.Anosov.Arcs.ArcFinite

/-! # Equidistribution from the plaque identities -/

@[expose] public section
open Set MeasureTheory Flows.Framework
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flow Flow.Normal Arcs
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M] [BorelSpace M]
    {A : Flow M} {μ ν σ : Measure M} {φ : M → ℝ} {P : ℝ}

/-- Equidistribution on individual strong arcs.
Use the same three plaque identities as in the mixing theorem.
The cover is independent of the inner intervals and the exponents. -/
theorem PlaqueFormula.arcs (ho : A.Oriented) (ht : A.TopMixing)
    (he : A.Equilibrium φ μ) (hn : A.Invariant ν) (hs : A.Invariant σ)
    (h : PlaqueFormula A μ φ P)
    (h₁ : PlaqueFormula A ν (potential A) 0)
    (h₂ : PlaqueFormula A σ (potential A.backward) 0) :
    ∃ (s : Finset (Box A.borelFlow)) (t : Finset (Box A.backward.borelFlow)),
      Covers A μ s ∧ Covers A.backward μ t ∧
      ∀ (I : ∀ i : s, Inner i.val) (J : ∀ j : t, Inner j.val),
      ∀ γ α : ℝ, γ ∈ Ioc (0 : ℝ) 1 → α ∈ Ioc (0 : ℝ) 1 →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        (∀ i : s, AtRate A.borelFlow μ (withInner i.val (I i)).toFamily γ α C c) ∧
        ∀ j : t, AtRate A.backward.borelFlow μ (withInner j.val (J j)).toFamily γ α C c := by
  let : IsFiniteMeasure μ := ⟨he.2.1.1.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨α,K,ha,ha',hf⟩ := he.1
  have h' : LocalProducts A μ φ P (fun _ _ _ => True) :=
    h.localProducts hf ⟨ha,ha'⟩ (fun _ _ _ _ _ => trivial)
  obtain ⟨ρ,ρ',hr,hr',g,g'⟩ := h'.weighted_boxes he.2.1.2
  exact measured_arcs ⟨ρ,hr,g⟩ ⟨ρ',hr',g'⟩ he.2.1.1 he.2.1.2
    (h.conclusions ho ht he hn hs h₁ h₂).2.1

end Flows.Anosov.Equilibrium

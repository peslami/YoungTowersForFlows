module

public import Flows.Anosov.Conformal.PlaqueProductFamilies
public import Flows.Anosov.Equilibrium.AppendixArcFormula

/-! # Uniform masses and conformality on both families of arcs -/

@[expose] public section
open MeasureTheory Set Filter Real Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flows.Anosov.Flow LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a P : ℝ}

/-- Conformal measures in arclength coordinates.
On every complete unit line, allow either choice of endpoints. A bounded
strong stable displacement after the time shift gives the tracking bound
by `stable_segment`. In reversed time the shift changes sign. -/
structure ConformalArcs (F : PlaqueFamily A φ P) : Prop where
  uniform : ∀ δ : ℝ, 0 < δ → ∃ m L : ℝ≥0∞, 0 < m ∧ L ≠ ⊤ ∧
    ∀ D : LeafDistance A ℝ F.a, D.UnitLine → ∀ u v : ℝ, δ ≤ v-u → v-u ≤ δ⁻¹ →
      ∀ Z : Set ℝ, Ioo u v ⊆ Z → Z ⊆ Icc u v →
      m ≤ D.leafMeasure F.ha φ P F.r Z ∧ D.leafMeasure F.ha φ P F.r Z ≤ L
  transport : ∀ D E : LeafDistance A ℝ F.a, D.UnitLine → E.UnitLine →
    ∀ (W V : Set ℝ) (f g s : ℝ → ℝ) (L R : ℝ), OrdConnected W →
      MapsTo f W V → MapsTo g V W → InvOn g f W V → ContinuousOn f W → ContinuousOn g V →
      ContinuousOn s W → (∀ p ∈ W, s p ≤ L) → 0 ≤ R →
      (∀ p ∈ W, A.Tracks (D.point p) (E.point (f p)) (s p) F.a R) →
      ∀ Z : Set ℝ, MeasurableSet Z → Z ⊆ W →
        E.leafMeasure F.ha φ P F.r (f '' Z) =
          ∫⁻ p in Z, ENNReal.ofReal (exp (A.omegaPlus φ P (D.point p) (E.point (f p)) (s p)))
            ∂D.leafMeasure F.ha φ P F.r

/-- Conformality on all complete lines. -/
theorem PlaqueFamily.conformal_arcs (F : PlaqueFamily A φ P)
    (hc : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine})
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-F.a*t))
    (hf : HolderControl φ α K) (hα : 0 < α) : ConformalArcs F := by
  constructor
  · intro δ hδ
    have h := F.mass.arcs hf hα F.hr F.translated F.hτ hδ
    rw [hc] at h
    exact h
  intro D E hD hE W V f g s L R hw h₁ h₂ hi h₃ h₄ hs hl hR ht Z hz he
  have h := F.mass
  rw [hc] at h
  exact h.interval_transport hf hα F.hr hu F.hτ hD hE hw h₁ h₂ hi h₃ h₄ hs hl hR ht hz he

/-- Both conformal families.
For the stable arcs the reversed density at shift −σ is ω⁻ at shift σ. -/
theorem ProductFamilies.conformal_arcs (H : ProductFamilies A φ P) :
    ConformalArcs H.F ∧ ConformalArcs H.G := by
  obtain ⟨_,_,ha,hf⟩ := H.regular
  exact ⟨H.F.conformal_arcs H.forward H.unstable hf ha,
    H.G.conformal_arcs H.reverse H.backward hf ha⟩

end Flows.Anosov.Equilibrium

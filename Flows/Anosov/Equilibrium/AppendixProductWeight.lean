module

public import Flows.Anosov.Equilibrium.AppendixWeakWeight
public import Flows.Anosov.Equilibrium.EquilibriumMeasuredProduct

/-! # Regularity of the transverse density in strong plaque coordinates -/

@[expose] public section
open Set MeasureTheory Real Flows.Framework
noncomputable section
namespace Flows.Anosov.Transverse
variable {M X : Type} [MetricSpace M] [ChartedSpace Space M] [MetricSpace X]
    {A : Flow M} {U : Set X} {p q z : X → M} {s : X → ℝ}
    {φ : M → ℝ} {α β K C T a R : ℝ}

/-- Transverse density.
The point z is on the strong unstable plaque of q and the shifted strong stable plaque of p. -/
def transverseDensity (A : Flow M) (φ : M → ℝ) (P c : ℝ)
    (p q z : X → M) (s : X → ℝ) (x : X) :=
  c * exp (A.omegaMinus φ P (q x) (z x) 0 + A.omegaPlus φ P (p x) (z x) (s x))

/-- Tracked plaque coordinates.
Use the same constants for the three points and the stable shift. -/
structure PlaqueCoordinates (A : Flow M) (U : Set X) (p q z : X → M) (s : X → ℝ)
    (β a C T R : ℝ) : Prop where
  exponent : 0 < β ∧ β ≤ 1
  rate : 0 < a
  constant : 0 ≤ C
  time : 0 < T
  radius : 0 ≤ R
  shift : ∀ x ∈ U, |s x| ≤ T
  regular : ∀ x ∈ U, ∀ y ∈ U, |s x - s y| ≤ C * dist x y ^ β
  first : ∀ x ∈ U, ∀ y ∈ U, dist (p x) (p y) ≤ C * dist x y ^ β
  second : ∀ x ∈ U, ∀ y ∈ U, dist (q x) (q y) ≤ C * dist x y ^ β
  point : ∀ x ∈ U, ∀ y ∈ U, dist (z x) (z y) ≤ C * dist x y ^ β
  stable : ∀ x ∈ U, A.Tracks (p x) (z x) (s x) a R
  unstable : ∀ x ∈ U, A.backward.Tracks (q x) (z x) 0 a R

/-- Transverse Hölder density.
Choose the exponent before the plaque coordinates, pressure and normalization. -/
theorem transverse_weight (A : Flow M) (hφ : HolderControl φ α K)
    (hα : 0 < α ∧ α ≤ 1) (hβ : 0 < β ∧ β ≤ 1) (ha : 0 < a) :
    ∃ η : ℝ, (0 < η ∧ η ≤ 1) ∧ ∀ (P c : ℝ), 0 < c →
      ∀ (p q z : X → M) (s : X → ℝ) (C T R : ℝ),
      PlaqueCoordinates A U p q z s β a C T R →
      Weight U η (transverseDensity A φ P c p q z s) := by
  obtain ⟨γ,hγ,h⟩ := tracked_weight (U := U) A hφ hα hβ ha
  obtain ⟨δ,hδ,g⟩ := tracked_weight (U := U) A.backward hφ hα hβ ha
  have hi := lt_min hγ.1 hδ.1
  refine ⟨min γ δ,⟨hi,(min_le_left _ _).trans hγ.2⟩,?_⟩
  intro P c hc p q z s C T R H
  have hu := h P p z s C T R H.constant H.time H.radius H.shift H.regular H.first H.point H.stable
  have hv := g P q z (fun _ => 0) C T R H.constant H.time H.radius
    (fun _ _ => by simpa using H.time.le)
    (fun x _ y _ => by simp only [sub_zero,abs_zero]; exact mul_nonneg H.constant (by positivity))
    H.second H.point H.unstable
  have hw := (Weight.const (D := U) (β := min γ δ) hc).mul
    ((weight_reduce hv hi.le (min_le_right _ _)).mul (weight_reduce hu hi.le (min_le_left _ _)))
  unfold transverseDensity Flow.omegaMinus
  simpa only [neg_zero,exp_add] using hw

end Flows.Anosov.Transverse

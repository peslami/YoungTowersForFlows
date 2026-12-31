module

public import Flows.Anosov.Conformal.AppendixPlaques

/-! # Weighted separated subsets of an unstable arc -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

/-- Terminal separation.
Compare distinct points at one fixed elapsed time in the intrinsic distance. -/
def SeparatedAt (D : LeafDistance A ℝ a) (t r : ℝ) (F : Finset ℝ) :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → r < D.d t x y

/-- Weight at one time. -/
def weight (D : LeafDistance A ℝ a) (φ : M → ℝ) (P t x : ℝ) :=
  exp (A.logCost φ P t (D.point x))

/-- Uniform upper estimate on separated sums.
The initial radius and final separation may differ. -/
def PackingUpper (C : Set (LeafDistance A ℝ a)) (φ : M → ℝ) (P δ r B : ℝ) :=
  ∀ D ∈ C, ∀ p t : ℝ, 0 ≤ t → ∀ F : Finset ℝ,
    (∀ x ∈ F, dist p x ≤ δ) → D.SeparatedAt t r F →
      ∑ x ∈ F, D.weight φ P t x ≤ B

/-- Uniform lower estimate on separated sums.
Only arbitrarily large durations are required. -/
def PackingLower (C : Set (LeafDistance A ℝ a)) (φ : M → ℝ) (P δ r c : ℝ) :=
  ∀ D ∈ C, ∀ p T : ℝ, ∃ t ≥ T, ∃ F : Finset ℝ,
    (∀ x ∈ F, dist p x ≤ δ) ∧ D.SeparatedAt t r F ∧
      c ≤ ∑ x ∈ F, D.weight φ P t x

/-- Translated coordinates.
An elapsed time gives a homeomorphism to the arclength coordinate at that time. -/
theorem Translated.coordinates (hc : Translated C) (hD : D ∈ C) (s : ℝ) :
    ∃ E ∈ C, ∃ e : ℝ ≃ₜ ℝ,
      (∀ x, E.point (e x) = A.act s (D.point x)) ∧
      (∀ t x y, E.d t (e x) (e y) = D.d (t+s) x y) ∧
      ∀ x y, D.d s x y = dist (e x) (e y) := by
  obtain ⟨E,hE,e,he,hd⟩ := hc D hD s
  exact ⟨E,hE,e,he,hd,fun x y => by rw [← E.initial,hd,zero_add]⟩

/-- Openness of terminal balls. -/
theorem Translated.isOpen_ball (hc : Translated C) (hD : D ∈ C) (p s r : ℝ) :
    IsOpen {x | D.d s p x < r} := by
  obtain ⟨_,_,e,_,_,hd⟩ := hc.coordinates hD s
  simp_rw [hd]
  exact isOpen_lt (continuous_const.dist e.continuous) continuous_const

/-- Splitting the weight at an earlier time. -/
theorem weight_split (hf : Continuous φ) {e : ℝ ≃ₜ ℝ}
    (he : ∀ x, E.point (e x) = A.act s (D.point x)) (P t x : ℝ) :
    D.weight φ P t x = D.weight φ P s x * E.weight φ P (t-s) (e x) := by
  unfold weight logCost
  rw [he,← exp_add]
  congr 1
  have h := Visits.total_add A hf s (t-s) (D.point x)
  rw [add_sub_cancel] at h
  rw [h]
  ring

end Flows.Anosov.Flow.LeafDistance

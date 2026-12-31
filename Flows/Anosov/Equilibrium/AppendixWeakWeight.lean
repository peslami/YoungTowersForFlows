module

public import Flows.Anosov.Equilibrium.AppendixFiniteShift
public import Flows.Anosov.Sections.SectionSpeed

/-! # Exponential weights along weak stable plaques -/

@[expose] public section
open Set MeasureTheory Real Flows.Framework
noncomputable section
namespace Flows.Anosov.Transverse
variable {M X : Type} [MetricSpace M] [ChartedSpace Space M] [MetricSpace X]
    {A : Flow M} {U : Set X} {p q : X → M} {s : X → ℝ}
    {φ : M → ℝ} {α β K C T a R : ℝ}

/-- Shifted origins.
Control the displacement of an origin when both the point and its shift vary. -/
theorem moved_bound (A : Flow M)
    (ht : ∀ x ∈ U, |s x| ≤ T)
    (hs : ∀ x ∈ U, ∀ y ∈ U, |s x - s y| ≤ C * dist x y ^ β)
    (hp : ∀ x ∈ U, ∀ y ∈ U, dist (p x) (p y) ≤ C * dist x y ^ β) :
    ∃ D ≥ C, ∀ x ∈ U, ∀ y ∈ U,
      dist (A.act (s x) (p x)) (A.act (s y) (p y)) ≤ D * dist x y ^ β := by
  obtain ⟨L,hL,hl⟩ := Records.bounded_times A T
  obtain ⟨V,hV,hv⟩ := A.orbit_speed
  refine ⟨max C (L*C+V*C),le_max_left _ _,?_⟩
  intro x hx y hy
  refine (dist_triangle _ (A.act (s x) (p y)) _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [add_mul,mul_assoc,mul_assoc]
  exact add_le_add ((hl _ (ht x hx) _ _).trans (mul_le_mul_of_nonneg_left
    (hp x hx y hy) hL.le)) ((hv _ _ _).trans (mul_le_mul_of_nonneg_left (hs x hx y hy) hV.le))

/-- Hölder weight of a tracked pair.
Subtract the finite shift cost from the integrated difference of the potential. -/
theorem tracked_weight (A : Flow M) (hφ : HolderControl φ α K) (hα : 0 < α ∧ α ≤ 1)
    (hβ : 0 < β ∧ β ≤ 1) (ha : 0 < a) :
    ∃ η : ℝ, (0 < η ∧ η ≤ 1) ∧ ∀ (P : ℝ) (p q : X → M) (s : X → ℝ) (C T R : ℝ),
      0 ≤ C → 0 < T → 0 ≤ R →
      (∀ x ∈ U, |s x| ≤ T) →
      (∀ x ∈ U, ∀ y ∈ U, |s x - s y| ≤ C * dist x y ^ β) →
      (∀ x ∈ U, ∀ y ∈ U, dist (p x) (p y) ≤ C * dist x y ^ β) →
      (∀ x ∈ U, ∀ y ∈ U, dist (q x) (q y) ≤ C * dist x y ^ β) →
      (∀ x ∈ U, A.Tracks (p x) (q x) (s x) a R) →
      Weight U η (fun x => exp (A.omegaPlus φ P (p x) (q x) (s x))) := by
  obtain ⟨γ,hγ,hw⟩ := orbit_weight (D := U) A hφ hα hβ ha
  have he := lt_min (mul_pos hβ.1 hα.1) hγ.1
  refine ⟨min (β*α) γ,⟨he,(min_le_right _ _).trans hγ.2⟩,?_⟩
  intro P p q s C T R hC hT hR ht hs hp hq h
  obtain ⟨D,hD,hd⟩ := moved_bound A ht hs hp
  have hf := finite_weight A hφ hα hβ hT hC ht hs hp P
  have g := (hw 1 (by simp) q (fun x => A.act (s x) (p x)) R D hR (hC.trans hD)
    (fun x hx y hy => (hq x hx y hy).trans (mul_le_mul_of_nonneg_right hD (by positivity)))
    hd (fun x hx t h' => by rw [one_mul,A.add]; exact h x hx t h'.le)).2
  have hg := (weight_reduce g he.le (min_le_right _ _)).mul
    (weight_reduce hf.inv he.le (min_le_left _ _))
  simp only [difference,one_mul,A.add] at hg
  simpa only [Flow.omegaPlus,Flow.weakGap,Real.exp_sub,div_eq_mul_inv] using hg

end Flows.Anosov.Transverse

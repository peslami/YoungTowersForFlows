module

public import Flows.Anosov.Passages.TransverseDifference

/-! # Weights from asymptotic orbit pairs -/

@[expose] public section
open Set MeasureTheory Real
noncomputable section
namespace Flows.Anosov.Transverse
variable {M X : Type} [MetricSpace M] [ChartedSpace Space M] [MetricSpace X]
    {D : Set X} {c C α β K b : ℝ} {A : Flow M} {φ : M → ℝ}

/-- Hölder weight for both time directions.
Use the same exponent for each pair of contracting Hölder parametrizations. -/
theorem orbit_weight (A : Flow M) (hφ : Flows.Framework.HolderControl φ α b)
    (hα : (0 < α ∧ α ≤ 1)) (hβ : (0 < β ∧ β ≤ 1)) (hc : 0 < c) :
    ∃ η : ℝ, (0 < η ∧ η ≤ 1) ∧ ∀ (s : ℝ), |s| = 1 → ∀ (p q : X → M) (K C : ℝ),
      0 ≤ K → 0 ≤ C →
      (∀ x ∈ D, ∀ y ∈ D, dist (p x) (p y) ≤ C * dist x y ^ β) →
      (∀ x ∈ D, ∀ y ∈ D, dist (q x) (q y) ≤ C * dist x y ^ β) →
      (∀ x ∈ D, ∀ t : ℝ, 0 < t →
        dist (A.act (s*t) (p x)) (A.act (s*t) (q x)) ≤ K*exp (-c*t)) →
      (∀ x ∈ D, IntegrableOn (difference A φ s p q x) (Ioi 0)) ∧
      Weight D η (fun x => exp (∫ t in Ioi (0:ℝ), difference A φ s p q x t)) := by
  have hcont := hφ.continuous hα.1
  have hb := hφ.nonneg
  have hφ := hφ.variation
  obtain ⟨P,L,hP,hL,hg⟩ := growth A
  have hp := zero_le_one.trans hP
  have he : (0 < β*α ∧ β*α ≤ 1) :=
    ⟨mul_pos hβ.1 hα.1,(mul_le_of_le_one_right hβ.1.le hα.2).trans hβ.2⟩
  have h₁ := mul_pos hα.1 hc
  have h₂ := mul_nonneg hL.le hα.1.le
  obtain ⟨ha,ha',_⟩ := fraction_bounds h₁ h₂
  refine ⟨β*α * fraction (α*c) (L*α),
    ⟨mul_pos he.1 ha,(mul_le_of_le_one_right he.1.le ha'.le).trans he.2⟩,?_⟩
  intro s hs p q K C hk hC hu hv hd
  let F := difference A φ s p q
  have htime (x : M) : Continuous (fun t : ℝ => φ (A.act (s*t) x)) :=
    hcont.comp (A.joint.comp ((continuous_const.mul continuous_id).prodMk continuous_const))
  have hm (x) (_hx : x ∈ D) : AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) :=
    ((htime (p x)).sub (htime (q x))).aestronglyMeasurable
  let R := max (b*K^α) (2*(b*(P*C)^α))
  have hr : 0 ≤ R := by unfold R; positivity
  have hl (x) (hx : x ∈ D) (t : ℝ) (ht : 0 < t) :
      |F x t| ≤ R * exp (-(α*c)*t) :=
    (difference_decay hα.1 hb hk hφ (hd x hx t ht)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  have hw (x) (hx : x ∈ D) (y) (hy : y ∈ D) (t : ℝ) (ht : 0 < t) :
      |F x t - F y t| ≤ R * dist x y ^ (β*α) * exp ((L*α)*t) := by
    have hp' := changed_label hα.1 hb hp hC hφ (hg s hs t ht.le) (hu x hx y hy)
    have hq' := changed_label hα.1 hb hp hC hφ (hg s hs t ht.le) (hv x hx y hy)
    unfold F difference
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add hp' hq').trans ?_)
    rw [← two_mul,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity)) (exp_pos _).le
  exact ⟨fun x hx => (integrate_decay h₁ (hm x hx) (hl x hx)).1,
    (asymptotic_weight h₁ h₂ hr he hm hl hw).2⟩

end Flows.Anosov.Transverse

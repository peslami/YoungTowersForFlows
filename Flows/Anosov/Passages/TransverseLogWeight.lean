module

public import Flows.Anosov.Passages.TransverseDecay

/-! # Hölder weights from time integrals -/

@[expose] public section
open Set MeasureTheory Real
noncomputable section
namespace Flows.Anosov.Transverse
variable {X : Type} [MetricSpace X] {D : Set X} {c C K α : ℝ}

/-- Lipschitz bound for exponentiation.
Use a common upper bound on the two arguments. -/
theorem exp_change {x y : ℝ} (hx : x ≤ K) (hy : y ≤ K) :
    |exp x - exp y| ≤ exp K * |x-y| := by
  have main (a b : ℝ) (ha : a ≤ K) : exp a - exp b ≤ exp K * |a-b| := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (exp_pos a).le
    rw [← exp_add,add_sub_cancel] at he
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ha) (abs_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos a).le)
    linarith
  exact abs_sub_le_iff.mpr ⟨main x y hx,by rw [abs_sub_comm]; exact main y x hy⟩

/-- Hölder regularity of the integral.
Integrate the interpolated estimate for the differences of the integrands. -/
theorem asymptotic_integral {F : X → ℝ → ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hk : 0 ≤ K)
    (hm : ∀ x ∈ D, AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)))
    (he : ∀ x ∈ D, ∀ t : ℝ, 0 < t → |F x t| ≤ K * exp (-c*t))
    (hd : ∀ x ∈ D, ∀ y ∈ D, ∀ t : ℝ, 0 < t →
      |F x t - F y t| ≤ K * dist x y ^ α * exp (C*t)) :
    (∀ x ∈ D, IntegrableOn (F x) (Ioi 0) ∧ |∫ t in Ioi (0:ℝ), F x t| ≤ K/c) ∧
    ∀ x ∈ D, ∀ y ∈ D,
      |(∫ t in Ioi (0:ℝ), F x t) - ∫ t in Ioi (0:ℝ), F y t| ≤
        (4*K/c) * dist x y ^ (α * fraction c C) := by
  have hi := fun x hx => integrate_decay hc (hm x hx) (he x hx)
  refine ⟨hi,?_⟩
  intro x hx y hy
  have hk' : 0 ≤ 2*K := by positivity
  have hh (t : ℝ) (ht : 0 < t) :
      |F x t - F y t| ≤ 2*K*dist x y ^ (α*fraction c C)*exp (-(c/2)*t) := by
    apply interpolate hc hC hk' dist_nonneg (abs_nonneg _)
    · exact (abs_sub _ _).trans ((add_le_add (he x hx t ht) (he y hy t ht)).trans_eq (by ring))
    exact (hd x hx y hy t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (exp_pos _).le)
  rw [← integral_sub (hi x hx).1 (hi y hy).1]
  refine (integrate_decay (half_pos hc) ((hm x hx).sub (hm y hy)) hh).2.trans_eq ?_
  field_simp
  ring

/-- Weight from a bounded logarithm.
Exponentiate a bounded Hölder function with the same exponent. -/
theorem exp_weight {f : X → ℝ} {L : ℝ}
    (hk : 0 ≤ K) (hb : ∀ x ∈ D, |f x| ≤ L)
    (hd : ∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ K * dist x y ^ α) :
    Weight D α (fun x => exp (f x)) := by
  refine ⟨exp (-L),exp L,exp L*K,exp_pos _,exp_pos _,by positivity,?_,?_⟩
  · intro x hx
    exact ⟨exp_le_exp.mpr (abs_le.mp (hb x hx)).1,exp_le_exp.mpr (abs_le.mp (hb x hx)).2⟩
  intro x hx y hy
  rw [mul_assoc]
  exact (exp_change (abs_le.mp (hb x hx)).2 (abs_le.mp (hb y hy)).2).trans
    (mul_le_mul_of_nonneg_left (hd x hx y hy) (exp_pos _).le)

/-- Weight from an exponentially decaying family.
Combine the variation and absolute bounds for the integral. -/
theorem asymptotic_weight {F : X → ℝ → ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hk : 0 ≤ K) (hα : (0 < α ∧ α ≤ 1))
    (hm : ∀ x ∈ D, AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)))
    (he : ∀ x ∈ D, ∀ t : ℝ, 0 < t → |F x t| ≤ K * exp (-c*t))
    (hd : ∀ x ∈ D, ∀ y ∈ D, ∀ t : ℝ, 0 < t →
      |F x t - F y t| ≤ K * dist x y ^ α * exp (C*t)) :
    (0 < α * fraction c C ∧ α * fraction c C ≤ 1) ∧
      Weight D (α * fraction c C) (fun x => exp (∫ t in Ioi (0:ℝ), F x t)) := by
  obtain ⟨hp,hp',_⟩ := fraction_bounds hc hC
  obtain ⟨hi,hd'⟩ := asymptotic_integral hc hC hk hm he hd
  exact ⟨⟨mul_pos hα.1 hp,(mul_le_of_le_one_right hα.1.le hp'.le).trans hα.2⟩,
    exp_weight (by positivity) (fun _ hx => (hi _ hx).2) hd'⟩

end Flows.Anosov.Transverse

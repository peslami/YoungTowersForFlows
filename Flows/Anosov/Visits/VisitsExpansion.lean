module

public import Flows.Anosov.Visits.VisitsCompare

/-! # Comparing deficits up to a fixed time -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {χ : M → ℝ} {a ε t C ρ : ℝ} {x y : M}

/-- Truncated comparison.
Split the deficit at the expansion time. -/
theorem Visit.until (h : Visit χ) (ht : 0 ≤ t) (hy : deficit A χ a y ≠ ∞)
    (hx : deficit A χ a (A.act t x) ≠ ∞)
    (hc : ∀ u : ℝ, 0 ≤ u → u ≤ t → total A χ u y - total A χ u x ≤ C) :
    deficit A χ a x ≠ ∞ ∧ (deficit A χ a x).toReal ≤
      (deficit A χ a y).toReal + C + (deficit A χ a (A.act t x)).toReal := by
  apply finite_bound
  intro u hu
  rcases le_total u t with hut|hut
  · linarith [hc u hu hut, at_duration hy hu,
      ENNReal.toReal_nonneg (a := deficit A χ a (A.act t x))]
  have he := h.add A t (u-t) x
  rw [show t+(u-t)=u by ring] at he
  linarith [hc t ht le_rfl, at_duration hy ht, at_duration hx (sub_nonneg.mpr hut)]

/-- Squared weight bound.
Separate the terminal deficit from the comparison cost. -/
theorem Visit.square (h : Visit χ) (ht : 0 ≤ t) (hy : deficit A χ a y ≠ ∞)
    (he : 0 ≤ ε) (hr : 4*ε ≤ ρ) (hc : 0 ≤ C)
    (hu : ∀ u : ℝ, 0 ≤ u → u ≤ t → total A χ u y - total A χ u x ≤ C) :
    weight A χ a ε x ^ 2 ≤ weight A χ a ε y ^ 2 *
      (ENNReal.ofReal (exp (ρ*C)) + weight A χ a ρ (A.act t x)) := by
  by_cases hx : deficit A χ a (A.act t x) = ∞
  · have hp : weight A χ a ε y ≠ 0 := by
      simp [weight,hy,ENNReal.ofReal_eq_zero,not_le,exp_pos]
    rw [show weight A χ a ρ (A.act t x) = ∞ by simp [weight,hx],add_top,
      ENNReal.mul_top (pow_ne_zero _ hp)]
    exact le_top
  obtain ⟨hf,hb⟩ := h.until ht hy hx hu
  simp only [weight,hf,hy,hx,ite_false]
  rw [← ENNReal.ofReal_pow (exp_pos _).le,← ENNReal.ofReal_pow (exp_pos _).le,
    ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
    ← ENNReal.ofReal_mul (sq_nonneg _),← exp_nat_mul,← exp_nat_mul]
  apply ENNReal.ofReal_le_ofReal
  norm_num only [Nat.cast_ofNat]
  rcases le_total C (deficit A χ a (A.act t x)).toReal with H|H
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (exp_pos _).le) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hb he,mul_le_mul_of_nonneg_left H he,
      mul_le_mul_of_nonneg_right hr (hc.trans H)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (exp_pos _).le) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hb he,mul_le_mul_of_nonneg_left H he,
    mul_le_mul_of_nonneg_right hr hc]


end Flows.Anosov.Visits

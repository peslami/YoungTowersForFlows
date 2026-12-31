module

public import Flows.Anosov.Visits.VisitsEndpoint

/-! # Reciprocals of improper integrals -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable {D : ℝ} {x y : M}

/-- Reciprocal.
Assign zero to the reciprocal of an infinite integral. -/
def reciprocal (A : Flow M) (F : M → ℝ) (x : M) := (improper A F x).toReal⁻¹

/-- Comparison of improper integrals.
Allow either integral to diverge. -/
theorem improper_le (h : ∀ t, 0 ≤ t → total A F t y - total A F t x ≤ D) :
    improper A F y ≤ ENNReal.ofReal (exp D) * improper A F x := by
  rw [improper,improper,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ici
  intro t ht
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (sub_le_iff_le_add.mp (h t ht)))

/-- One-sided bound for reciprocals.
Combine the exponential comparison with a uniform positive lower bound. -/
theorem reciprocal_sub (hF : Continuous F) (hf : ∀ p, |F p| ≤ B) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (h : ∀ t, 0 ≤ t → total A F t y - total A F t x ≤ D) :
    reciprocal A F x - reciprocal A F y ≤ exp B * D := by
  unfold reciprocal
  by_cases hx : improper A F x = ∞
  · rw [hx,ENNReal.toReal_top,inv_zero,zero_sub]
    exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  have hu := improper_le h
  have hy : improper A F y ≠ ∞ :=
    (hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hx))).ne
  have hlo (p : M) (hp : improper A F p ≠ ∞) :
      exp (-B) ≤ (improper A F p).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hp).mp (improper_lower A hF hf hb p)
  have hp := (exp_pos _).trans_le (hlo x hx)
  have hq := (exp_pos _).trans_le (hlo y hy)
  have h₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx) hu
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le] at h₁
  have h₂ := one_div_le_one_div_of_le hq h₁
  rw [one_div,one_div,mul_inv_rev,← exp_neg] at h₂
  have h₃ := one_div_le_one_div_of_le (exp_pos _) (hlo x hx)
  rw [one_div,one_div,← exp_neg,neg_neg] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (add_one_le_exp (-D)) (inv_nonneg.mpr hp.le)
  linarith [mul_le_mul_of_nonneg_right h₃ hd]


end Flows.Anosov.Visits

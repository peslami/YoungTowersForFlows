module

public import Flows.Anosov.Passages.TransverseGrowth
public import Flows.Anosov.Passages.TransverseWeight
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Interpolation for decaying integrands -/

@[expose] public section
open Set MeasureTheory Real
noncomputable section
namespace Flows.Anosov.Transverse
variable {c C K α d t x : ℝ}

/-- Interpolation parameter.
Choose the exponent that retains half the initial decay rate. -/
def fraction (c C : ℝ) := c / (2 * (c+C))

/-- Bounds on the parameter.
Verify positivity and the relation between the growth and decay rates. -/
theorem fraction_bounds (hc : 0 < c) (hC : 0 ≤ C) :
    0 < fraction c C ∧ fraction c C < 1 ∧
    (-c)*(1-fraction c C) + C*fraction c C = -(c/2) := by
  unfold fraction
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith),?_⟩
  have hp := add_pos_of_pos_of_nonneg hc hC
  field_simp
  ring

/-- Interpolation inequality.
Take complementary powers of the two bounds to gain integrable exponential decay. -/
theorem interpolate (hc : 0 < c) (hC : 0 ≤ C) (hk : 0 ≤ K) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (ha : x ≤ K * exp (-c*t)) (hb : x ≤ K * d^α * exp (C*t)) :
    x ≤ K * d^(α*fraction c C) * exp (-(c/2)*t) := by
  obtain ⟨hp,hp',he⟩ := fraction_bounds hc hC
  let p := fraction c C
  have hl : 0 ≤ 1-p := sub_nonneg.mpr hp'.le
  calc
    x = x^(1-p) * x^p := by rw [← Real.rpow_add_of_nonneg hx hl hp.le,sub_add_cancel,Real.rpow_one]
    _ ≤ (K * exp (-c*t))^(1-p) * (K * d^α * exp (C*t))^p :=
      mul_le_mul (Real.rpow_le_rpow hx ha hl) (Real.rpow_le_rpow hx hb hp.le)
        (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hk (exp_pos _).le,
        Real.mul_rpow (mul_nonneg hk (Real.rpow_nonneg hd _)) (exp_pos _).le,
        Real.mul_rpow hk (Real.rpow_nonneg hd _),← Real.exp_mul,← Real.exp_mul,
        ← Real.rpow_mul hd]
      have hg : K^(1-p) * K^p = K := by
        rw [← Real.rpow_add_of_nonneg hk hl hp.le,sub_add_cancel,Real.rpow_one]
      have ht : exp ((-c*t)*(1-p)) * exp ((C*t)*p) = exp (-(c/2)*t) := by
        rw [← Real.exp_add,← he]
        congr 1
        unfold p
        ring
      calc
        _ = (K^(1-p)*K^p)*d^(α*p)*(exp ((-c*t)*(1-p))*exp ((C*t)*p)) := by ring
        _ = _ := by rw [hg,ht]

/-- Integral on the positive half-line.
Integrate the exponential bound to obtain absolute convergence. -/
theorem integrate_decay {f : ℝ → ℝ} (hc : 0 < c)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (he : ∀ t : ℝ, 0 < t → |f t| ≤ K * exp (-c*t)) :
    IntegrableOn f (Ioi 0) ∧ |∫ t in Ioi (0:ℝ), f t| ≤ K/c := by
  have hn : -c < 0 := neg_neg_of_pos hc
  have hi := (integrableOn_exp_mul_Ioi hn 0).const_mul K
  have hh : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ K * exp (-c*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact he t ht
  have hf := hi.mono' hm hh
  refine ⟨hf,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hf.norm hi hh).trans_eq ?_)
  rw [integral_const_mul,integral_exp_mul_Ioi hn,mul_zero,Real.exp_zero]
  field_simp

end Flows.Anosov.Transverse

module

public import Flows.Anosov.Visits.VisitsBorel

/-! # Reduction to integer durations -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {χ : M → ℝ} {a ε t : ℝ} {x : M}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Uniform bound for the weight.
Pass from estimates at all durations to a supremum. -/
theorem weight_le {D : ℝ≥0∞} (he : 0 < ε)
    (h : ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal (exp (ε*(a*t-total A χ t x))) ≤ D) :
    weight A χ a ε x ≤ D := by
  by_cases hd : D = ∞
  · rw [hd]
    exact le_top
  have hu (t : ℝ) (ht : 0 ≤ t) := (ENNReal.ofReal_le_iff_le_toReal hd).mp (h t ht)
  have hp := (exp_pos _).trans_le (hu 0 le_rfl)
  have hh (t : ℝ) (ht : 0 ≤ t) : a*t-total A χ t x ≤ log D.toReal / ε := by
    rw [le_div_iff₀ he,mul_comm,← exp_le_exp,exp_log hp]
    exact hu _ ht
  obtain ⟨hf,hb⟩ := finite_bound hh
  simp only [weight,hf,ite_false,ENNReal.ofReal_le_iff_le_toReal hd]
  refine (exp_le_exp.mpr ?_).trans_eq (exp_log hp)
  rw [mul_comm]
  exact (le_div_iff₀ he).mp hb

/-- Shifted visit integral.
Integrate a constant minus the visit function. -/
theorem Visit.shifted (h : Visit χ) (A : Flow M) (b t : ℝ) (x : M) :
    total A (fun y => b - χ y) t x = b*t - total A χ t x := by
  rw [total,total,intervalIntegral.integral_sub intervalIntegrable_const (h.integrable A x _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t b]

/-- Series majorant.
Round the duration down and use nonnegativity on the remainder. -/
theorem Visit.weight_series (h : Visit χ) (A : Flow M) (ha : 0 ≤ a) (he : 0 < ε) (x : M) :
    weight A χ a ε x ≤ ENNReal.ofReal (exp (ε*a)) *
      ∑' n : ℕ, ENNReal.ofReal (future A (fun y => 2*a-χ y) ε n x) := by
  apply weight_le he
  intro t ht
  let n := ⌊t⌋₊
  have hn : (n:ℝ) ≤ t := Nat.floor_le ht
  have hn' : t < (n:ℝ)+1 := Nat.lt_floor_add_one t
  refine le_trans ?_ (mul_le_mul_right
    (le_tsum (fun i : ℕ => ENNReal.ofReal (future A (fun y => 2*a-χ y) ε i x)) n) _)
  rw [← ENNReal.ofReal_mul (exp_pos _).le,future,h.shifted,← exp_add,← mul_add]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ he.le
  have hs := h.add A n (t-n) x
  rw [show (n:ℝ)+(t-n) = t by ring] at hs
  linarith [h.nonneg A (sub_nonneg.mpr hn) (A.act n x),
    mul_le_mul_of_nonneg_left hn'.le ha,mul_nonneg ha (Nat.cast_nonneg n : (0:ℝ) ≤ n)]


end Flows.Anosov.Visits

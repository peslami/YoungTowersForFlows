module

public import Flows.Anosov.Visits.VisitsPlaque

/-! # Weight comparisons on plaques -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable {χ : M → ℝ} {x y : M} {a C ε : ℝ}

/-- Extended weight comparison.
Permit both deficits to diverge. -/
theorem weight_compare (h : ∀ t, 0 ≤ t → |total A χ t x - total A χ t y| ≤ C)
    (a : ℝ) (he : 0 ≤ ε) :
    weight A χ a ε x ≤ ENNReal.ofReal (exp (C*ε)) * weight A χ a ε y := by
  rcases alternatives h a with ⟨hx,hy⟩|⟨hx,hy,hb⟩
  · simp [weight,hx,hy,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne']
  simp only [weight,hx,hy,ite_false]
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp hb).2 he]

/-- Quotient of finite weights.
Transfer finiteness and bound the quotient in both directions. -/
theorem weight_quotient (h : ∀ t, 0 ≤ t → |total A χ t x - total A χ t y| ≤ C)
    (hy : deficit A χ a y ≠ ∞) (he : 0 ≤ ε) :
    deficit A χ a x ≠ ∞ ∧
    (weight A χ a ε x).toReal / (weight A χ a ε y).toReal ∈ Icc (exp (-C*ε)) (exp (C*ε)) := by
  rcases alternatives h a with ⟨_,hf⟩|⟨hx,_,hb⟩
  · exact (hy hf).elim
  refine ⟨hx,?_⟩
  simp only [weight,hx,hy,ite_false,ENNReal.toReal_ofReal (exp_pos _).le]
  rw [← exp_sub,mem_Icc,exp_le_exp,exp_le_exp]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 he]
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp hb).2 he]


end Flows.Anosov.Visits

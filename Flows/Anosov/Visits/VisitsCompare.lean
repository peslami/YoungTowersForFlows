module

public import Flows.Anosov.Visits.VisitsTail

/-! # Deficit comparison for two trajectories -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable {χ : M → ℝ} {x y : M} {a C ε ρ : ℝ}

/-- One-sided estimate.
Compare orbit integrals at every nonnegative time. -/
theorem deficit_compare (h : ∀ t, 0 ≤ t → total A χ t y - total A χ t x ≤ C)
    (hy : deficit A χ a y ≠ ∞) :
    deficit A χ a x ≠ ∞ ∧
      (deficit A χ a x).toReal ≤ (deficit A χ a y).toReal + C := by
  apply finite_bound
  intro t ht
  linarith [at_duration hy ht,h t ht]

/-- Finiteness alternatives.
Transfer finiteness and bounded difference in both directions. -/
theorem alternatives (h : ∀ t, 0 ≤ t → |total A χ t x - total A χ t y| ≤ C) (a : ℝ) :
    (deficit A χ a x = ∞ ∧ deficit A χ a y = ∞) ∨
    (deficit A χ a x ≠ ∞ ∧ deficit A χ a y ≠ ∞ ∧
      |(deficit A χ a x).toReal - (deficit A χ a y).toReal| ≤ C) := by
  have hu (t : ℝ) (ht : 0 ≤ t) : total A χ t y - total A χ t x ≤ C :=
    by linarith [(abs_le.mp (h t ht)).1]
  have hv (t : ℝ) (ht : 0 ≤ t) := (abs_le.mp (h t ht)).2
  by_cases hx : deficit A χ a x = ∞
  · exact Or.inl ⟨hx,Classical.byContradiction fun hy => (deficit_compare hu hy).1 hx⟩
  obtain ⟨hy,h₁⟩ := deficit_compare hv hx
  have h₂ := (deficit_compare hu hy).2
  exact Or.inr ⟨hx,hy,abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- Power comparison.
Include the case where the deficit is infinite. -/
theorem weight_power (A : Flow M) (χ : M → ℝ) (a : ℝ) {n : ℕ} (h : n*ε ≤ ρ) (x : M) : weight A χ a ε x ^ n ≤ weight A χ a ρ x := by
  by_cases hx : deficit A χ a x = ∞
  · simp [weight,hx]
  simp only [weight,hx,ite_false]
  rw [← ENNReal.ofReal_pow (exp_pos _).le,← exp_nat_mul,← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right h ENNReal.toReal_nonneg))


end Flows.Anosov.Visits

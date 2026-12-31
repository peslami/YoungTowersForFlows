module

public import Flows.Anosov.Visits.VisitsReciprocal

/-! # Visit functions with a reciprocal cutoff -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open scoped NNReal
variable {K : ℝ≥0} {φ : ℝ → ℝ} {χ : M → ℝ} {x y : M}

/-- Cutoff on the nonnegative half line.
Include the constant one and impose the plateau conditions separately when needed. -/
structure Cutoff (K : ℝ≥0) (φ : ℝ → ℝ) : Prop where
  range : ∀ u, 0 ≤ u → φ u ∈ Icc (0:ℝ) 1
  mono : MonotoneOn φ (Ici 0)
  lip : LipschitzOnWith K φ (Ici 0)

/-- Modified visit function.
Multiply the initial function by the cutoff evaluated at the reciprocal. -/
def visits (A : Flow M) (F χ : M → ℝ) (φ : ℝ → ℝ) (p : M) :=
  χ p * φ (reciprocal A F p)

/-- One-sided change in the cutoff.
Use monotonicity together with the Lipschitz bound. -/
theorem Cutoff.rise (h : Cutoff K φ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    φ p - φ q ≤ K * max 0 (p - q) := by
  rcases le_total p q with he|he
  · exact (sub_nonpos.mpr (h.mono hp hq he)).trans (by positivity)
  have h₁ := h.lip.dist_le_mul p hp q hq
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr he)] at h₁
  rw [max_eq_right (sub_nonneg.mpr he)]
  exact (le_abs_self _).trans h₁

/-- Nonnegative reciprocal.
Use the extended integral convention. -/
theorem reciprocal_nonneg (A : Flow M) (F : M → ℝ) (x : M) : 0 ≤ reciprocal A F x :=
  inv_nonneg.mpr ENNReal.toReal_nonneg

variable [MeasurableSpace M] [BorelSpace M]

/-- Measurability of the modified visits.
Restrict continuity of the cutoff to nonnegative arguments. -/
theorem Cutoff.visit (h : Cutoff K φ) (hχ : Visit χ) (A : Flow M)
    (hF : Continuous F) : Visit (visits A F χ φ) := by
  constructor
  · apply hχ.measurable.mul
    have hc : Continuous (fun t : ℝ => φ (max 0 t)) :=
      h.lip.continuousOn.comp_continuous (continuous_const.max continuous_id)
        (fun x => mem_Ici.mpr (le_max_left (0:ℝ) x))
    have hm : Measurable (reciprocal A F) := (improper_measurable A hF).ennreal_toReal.inv
    simpa only [Function.comp_def,max_eq_right (reciprocal_nonneg A F _)] using hc.measurable.comp hm
  intro p
  have hl := h.range _ (reciprocal_nonneg A F p)
  exact ⟨mul_nonneg (hχ.bounds p).1 hl.1,
    (mul_le_of_le_one_left hl.1 (hχ.bounds p).2).trans hl.2⟩

omit [BorelSpace M] in
/-- Difference of the visit functions.
Separate the initial variation and the increase of the reciprocal. -/
theorem Cutoff.difference (h : Cutoff K φ) (hχ : Visit χ) (A : Flow M)
    (F : M → ℝ) (x y : M) :
    visits A F χ φ x - visits A F χ φ y ≤
      |χ x - χ y| + K * max 0 (reciprocal A F x - reciprocal A F y) := by
  have hp := reciprocal_nonneg A F x
  have hq := reciprocal_nonneg A F y
  have h₁ := h.range _ hp
  have h₂ := hχ.bounds y
  have h₃ := (mul_le_mul_of_nonneg_right (le_abs_self (χ x - χ y)) h₁.1).trans
    (mul_le_of_le_one_right (abs_nonneg _) h₁.2)
  have h₄ := (mul_le_mul_of_nonneg_left (h.rise hp hq) h₂.1).trans
    (mul_le_of_le_one_left (by positivity) h₂.2)
  unfold visits
  linarith


end Flows.Anosov.Visits

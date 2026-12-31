module

public import Flows.Anosov.Scales.ScalesRecurrentPoint

/-! # A cutoff at the reciprocal integral -/

@[expose] public section
open Set Metric Real Filter MeasureTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {x : M} {F : M → ℝ} {δ : ℝ}

/-- Plateau function.
Scale a fixed Lipschitz cutoff to the required positive argument. -/
theorem plateau {u : ℝ} (hu : 0 < u) :
    ∃ (K : ℝ≥0) (φ : ℝ → ℝ), Cutoff K φ ∧
      (∀ᶠ x in 𝓝[≥] (0:ℝ), φ x = 0) ∧ (∀ᶠ x in 𝓝 u, φ x = 1) := by
  let a := 3 / u
  have ha : 0 < a := by unfold a; positivity
  have he : a*u = 3 := div_mul_cancel₀ _ hu.ne'
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hf : LipschitzWith K (fun x : ℝ => a*x-1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos ha]
    exact le_rfl
  refine ⟨K,(fun x => min (max 0 (a*x-1)) 1),
    ⟨fun x _ => ⟨le_min (le_max_left _ _) zero_le_one,min_le_right _ _⟩,?_,
      ((hf.const_max 0).min_const 1).lipschitzOnWith⟩,?_,?_⟩
  · intro x _ y _ h
    exact min_le_min (max_le_max le_rfl (sub_le_sub_right (mul_le_mul_of_nonneg_left h ha.le) _))
      le_rfl
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < u/3 by positivity))]
      with x hx
    have hr := mul_lt_mul_of_pos_left hx ha
    rw [max_eq_left (by linarith : a*x-1 ≤ 0),min_eq_left zero_le_one]
  filter_upwards [lt_mem_nhds (show 2*u/3 < u by linarith)] with x hx
  have hr := mul_lt_mul_of_pos_left hx ha
  exact min_eq_right (le_max_of_le_right (by linarith))

/-- Plateau at a point.
Use positivity of the reciprocal of a finite discounted integral. -/
theorem plateau_at (hf : Continuous F) (hx : improper A F x ≠ ∞) :
    ∃ (K : ℝ≥0) (φ : ℝ → ℝ), Cutoff K φ ∧ (∀ᶠ u in 𝓝[≥] (0:ℝ), φ u = 0) ∧
      (∀ᶠ u in 𝓝 (reciprocal A F x), φ u = 1) := by
  let := A.compact
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hb (x : M) : |F x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x (mem_univ x)
  have h₀ : 0 < improper A F x := (ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le
    (improper_lower A hf hb ((abs_nonneg _).trans (hb x)) x)
  exact plateau (inv_pos.mpr (ENNReal.toReal_pos h₀.ne' hx))

end Flows.Anosov.Scales

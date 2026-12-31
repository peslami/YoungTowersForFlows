module

public import Flows.Anosov.Visits.VisitsPositiveEndpoint

/-! # Integrated reciprocal differences -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable {x y : M} {T G : ℝ} {g : ℝ → ℝ}

/-- Positive reciprocal difference.
Apply the comparison to the logarithm of the ratio of two improper integrals. -/
theorem excess (hF : Continuous F) (hf : ∀ p, |F p| ≤ B) (hb : 0 ≤ B)
    (hx : improper A F x ≠ ∞) (hy : improper A F y ≠ ∞)
    (hT : 0 ≤ T) (hg : Continuous g)
    (hd : ∀ s ∈ Icc 0 T, |F (A.act s x) - F (A.act s y)| ≤ g s) :
    (∫ s in (0:ℝ)..T, max 0 (reciprocal A F (A.act s x) - reciprocal A F (A.act s y))) ≤
      max 0 (log (improper A F (A.act T y)).toReal - log (improper A F (A.act T x)).toReal) +
        ∫ s in (0:ℝ)..T, g s := by
  apply positive_endpoint (l := fun t => log (improper A F (A.act t y)).toReal -
      log (improper A F (A.act t x)).toReal) hT
    ((finite_reciprocal hF hf hb hx).sub (finite_reciprocal hF hf hb hy)) hg
    (fun t ht => (abs_nonneg _).trans (hd _ ht))
  · intro t ht
    exact ((finite_log_derivative hF hf hb hy ht).sub
      (finite_log_derivative hF hf hb hx ht)).continuousWithinAt
  · intro t _ hl
    have hp := finite_pos hF hf hb hx t
    have hq := finite_pos hF hf hb hy t
    have h := (log_le_log_iff hq hp).mp (sub_nonpos.mp hl)
    simpa only [Pi.sub_apply,reciprocal,one_div] using sub_nonpos.mpr (one_div_le_one_div_of_le hq h)
  intro t ht hl
  have hp := finite_pos hF hf hb hx t
  have hq := finite_pos hF hf hb hy t
  have h := (log_lt_log_iff hp hq).mp (sub_pos.mp hl)
  have hr : 0 ≤ reciprocal A F (A.act t x) - reciprocal A F (A.act t y) := by
    simpa only [reciprocal,one_div] using sub_nonneg.mpr (one_div_le_one_div_of_le hp h.le)
  refine ⟨_,((finite_log_derivative hF hf hb hy ht.1).sub
    (finite_log_derivative hF hf hb hx ht.1)).mono (Ici_subset_Ici.mpr ht.1),?_⟩
  simp only [Pi.sub_apply,max_eq_right hr]
  linarith only [(abs_le.mp (hd t (Ico_subset_Icc_self ht))).1]

/-- Endpoint cost.
Control the negative logarithm by the uniform lower bound. -/
theorem log_cost (hF : Continuous F) (hf : ∀ p, |F p| ≤ B) (hb : 0 ≤ B)
    (hx : improper A F x ≠ ∞) (y : M) :
    max 0 (log (improper A F y).toReal - log (improper A F x).toReal) ≤
      B + log⁺ (improper A F y).toReal := by
  have h₀ := (ENNReal.ofReal_le_iff_le_toReal hx).mp (improper_lower A hF hf hb x)
  have h₁ := Real.log_le_log (exp_pos _) h₀
  rw [log_exp] at h₁
  apply max_le (add_nonneg hb posLog_nonneg)
  rw [posLog_apply]
  linarith [le_max_right (0:ℝ) (log (improper A F y).toReal)]


end Flows.Anosov.Visits

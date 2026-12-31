module

public import Flows.Anosov.Passages.PassageDistortion
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Derivative size for a prescribed final width -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Passage
variable {f : ℕ → ℝ → ℝ} {I : Set ℝ} {n : ℕ} {m H η a b x D : ℝ}

/-- Ratio estimate.
Exponentiate the logarithmic distortion bound. -/
theorem ratio {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : log |p| - log |q| ≤ D) : |p| ≤ exp D * |q| := by
  have he := exp_le_exp.mpr h
  rw [exp_sub,exp_log (abs_pos.mpr hp),exp_log (abs_pos.mpr hq)] at he
  exact (div_le_iff₀ (abs_pos.mpr hq)).mp he

/-- Derivative and width.
Compare the derivative at any point with a mean value on the interval. -/
theorem width (hf : Regular f I n m H η) (hab : a < b) (hi : Icc a b ⊆ I) (hx : x ∈ I)
    (hd : ∀ u ∈ I, ∀ v ∈ I,
      |log |deriv (coord f n) u| - log (|deriv (coord f n) v|)| ≤ D) :
    |coord f n b - coord f n a| ≤ exp D * (|deriv (coord f n) x| * (b-a)) ∧
    |deriv (coord f n) x| * (b-a) ≤ exp D * |coord f n b - coord f n a| := by
  have hc : DifferentiableOn ℝ (coord f n) I :=
    fun _ hy => (hf.derivative le_rfl hy).1.differentiableWithinAt
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope (coord f n) hab (hc.continuousOn.mono hi)
    (hc.mono (Ioo_subset_Icc_self.trans hi))
  have hu' := hi (Ioo_subset_Icc_self hu)
  have hs := sub_pos.mpr hab
  have hw : |coord f n b - coord f n a| = |deriv (coord f n) u| * (b-a) := by
    rw [he,abs_div,abs_of_pos hs,div_mul_cancel₀ _ hs.ne']
  have hv := (hf.derivative le_rfl hu').2.1
  have hx' := (hf.derivative le_rfl hx).2.1
  rw [hw,← mul_assoc,← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (ratio hv hx' (le_of_abs_le (hd u hu' x hx))) hs.le,
    mul_le_mul_of_nonneg_right (ratio hx' hv (le_of_abs_le (hd x hx u hu'))) hs.le⟩

/-- Stable derivative from the Jacobian.
Combine the product estimate with a fixed range of unstable widths. -/
theorem stable_width {g : ℝ → ℝ} {y j c C l L : ℝ}
    (hf : Regular f I n m H η) (hab : a < b) (hi : Icc a b ⊆ I) (hx : x ∈ I)
    (hd : ∀ u ∈ I, ∀ v ∈ I,
      |log |deriv (coord f n) u| - log (|deriv (coord f n) v|)| ≤ D)
    (hl : 0 < l) (hL : 0 < L)
    (hw : |coord f n b - coord f n a| ∈ Icc l L)
    (hh : |deriv (coord f n) x * deriv g y| ∈ Icc (c*j) (C*j)) :
    |deriv g y| ∈ Icc (c / (exp D * L) * ((b-a)*j)) (exp D * C / l * ((b-a)*j)) := by
  obtain ⟨h₁,h₂⟩ := width hf hab hi hx hd
  rw [abs_mul] at hh
  have hs := sub_pos.mpr hab
  have h₃ := mul_le_mul_of_nonneg_right
    (h₂.trans (mul_le_mul_of_nonneg_left hw.2 (exp_pos _).le)) (abs_nonneg (deriv g y))
  have h₄ := mul_le_mul_of_nonneg_right (hw.1.trans h₁) (abs_nonneg (deriv g y))
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [h₃,mul_le_mul_of_nonneg_right hh.1 hs.le]
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  linarith only [h₄,mul_le_mul_of_nonneg_left hh.2 (mul_pos (exp_pos D) hs).le]

end Flows.Anosov.Passage

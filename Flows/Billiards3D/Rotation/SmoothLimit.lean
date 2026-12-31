import Flows.Billiards3D.Rotation.SmoothCover

/-! # Passing the angular estimate to the terminal observation -/

open Billiard3D MeasureTheory Set Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Smoothing
open Rotation
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {K : Set J} {M : ℝ} {φ : J → ℝ}

/-- Limit of smooth tests.
The signed density need only be integrable and carried by the compact
set after mapping the labels into position, velocity and time. -/
theorem integral_bound (hk : IsCompact K) (hm : 0 ≤ M) (hl : LocalBound K φ M)
    (hi : ∀ x ∈ K, ∃ r > 0, InjOn (chart x.2) (K ∩ ball x r))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : Ω → ℝ} {j : Ω → J}
    (hd : Integrable d μ) (hs : ∀ᵐ x ∂μ, d x ≠ 0 → j x ∈ K)
    (hp : Integrable (fun x => d x * φ (j x)) μ)
    {E : ℝ} (hb : ∀ H : J → ℝ, ContDiff ℝ 1 H → HasCompactSupport H →
      (∀ x ∈ K, FlatAt H x) → ∀ B : ℝ, 0 < B →
      (∀ x ∈ K, ∀ a, |angularTest H x a| ≤ B*‖a‖) →
      Integrable (fun x => d x * H (j x)) μ ∧ |∫ x, d x * H (j x) ∂μ| ≤ B*E) :
    |∫ x, d x * φ (j x) ∂μ| ≤ M*E := by
  by_contra! h
  obtain ⟨ε,he,hε⟩ := exists_pos_mul_lt (sub_pos.mpr h) ((∫ x, ‖d x‖ ∂μ)+E)
  obtain ⟨H,hH,hc,hf,ha⟩ := smooth_test hk hm hl hi he
  obtain ⟨hg,hu⟩ := hb H hH hc hf (M+ε) (by positivity) (fun x hx => (ha x hx).2)
  have herr : |(∫ x, d x * φ (j x) ∂μ) - ∫ x, d x * H (j x) ∂μ| ≤
      (∫ x, ‖d x‖ ∂μ)*ε := by
    rw [← integral_sub hp hg,← Real.norm_eq_abs,← integral_mul_const]
    refine norm_integral_le_of_norm_le (hd.norm.mul_const ε) ?_
    filter_upwards [hs] with x hx
    rw [← mul_sub,norm_mul]
    by_cases h₀ : d x = 0
    · simp [h₀]
    rw [Real.norm_eq_abs (φ _ - H _)]
    exact mul_le_mul_of_nonneg_left (ha _ (hx h₀)).1 (norm_nonneg _)
  have hh := (abs_sub_abs_le_abs_sub _ _).trans herr
  linarith

end Flows.Billiards3D.Front.Smoothing

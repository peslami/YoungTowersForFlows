import Flows.Billiards3D.Transport.TransportSeed

/-! # Uniform variation of the initial signed density -/

open Billiard3D MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
variable {C δ e : ℝ} {z a : E2} {m ψ : E2 → ℝ} {κ : ℝ → ℝ}

/-- One integrable clock envelope for all three parts. -/
theorem seed_envelope (h : Kernels z δ e C m ψ κ) (hd : 0 < δ)
    (hc : 0 ≤ C) (ha : ‖a‖ ≤ e) (p : E2 × ℝ) (s : ℝ) :
    |seed δ z a m κ p s| ≤ 2*C*(κ s + δ*e*|deriv κ s|) := by
  have he := (norm_nonneg _).trans ha
  have hs := h.clock.nonneg s
  by_cases hu : m p.1 = 0
  · simp only [seed,hu,mul_zero,zero_mul,abs_zero]
    positivity
  have hx : ‖p.1-z‖ ≤ δ := by simpa [dist_eq_norm] using (mem_ball.mp (h.disk _ hu)).le
  rw [seed,abs_mul]
  apply mul_le_mul (scaled_kernel h hd hc _) _ (abs_nonneg _) (by positivity)
  split
  · rw [abs_of_nonneg hs]
    exact le_add_of_nonneg_right (by positivity)
  split
  · rw [abs_neg,abs_of_nonneg hs]
    exact le_add_of_nonneg_right (by positivity)
  have hh := Rotation.coefficient_bound hx ha
  rw [abs_neg] at hh
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans (le_add_of_nonneg_left hs)

/-- Initial variation and integrability over all the labels. -/
theorem seed_bounds (h : Kernels z δ e C m ψ κ) (hd : 0 < δ)
    (hc : 0 ≤ C) (ha : ‖a‖ ≤ e) (he : e ≤ 1) (hk : ContDiff ℝ 1 κ) :
    Integrable (Function.uncurry (seed δ z a m κ)) ((diskLabels z δ).prod volume) ∧
    ∀ p, Integrable (seed δ z a m κ p) ∧ size (seed δ z a m κ p) ≤ 2*C*(1+2*C) := by
  have h₁ : Integrable κ := Integrable.of_integral_ne_zero (by rw [h.clock.total]; norm_num)
  have hκ : HasCompactSupport κ :=
    (isCompact_Icc (a := -δ) (b := δ)).of_isClosed_subset (isClosed_tsupport _) <|
      closure_minimal (fun s hs => abs_le.mp (h.interval s hs)) isClosed_Icc
  have h₂ : Integrable (fun s => |deriv κ s|) := ((hk.continuous_deriv le_rfl).integrable_of_hasCompactSupport hκ.deriv).abs
  let W := fun s => 2*C*(κ s + δ*e*|deriv κ s|)
  have hi : Integrable W := (h₁.add (h₂.const_mul (δ*e))).const_mul (2*C)
  have hm := seed_meas (a := a) h hk
  have := label_finite z hd
  constructor
  · apply (hi.comp_snd (diskLabels z δ)).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact seed_envelope h hd hc ha _ _
  intro p
  have hp : Integrable (seed δ z a m κ p) := by
    apply hi.mono' ((hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    exact Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs]; exact seed_envelope h hd hc ha _ _
  refine ⟨hp,(integral_mono hp.abs hi (seed_envelope h hd hc ha p)).trans ?_⟩
  unfold W
  rw [integral_const_mul,integral_add h₁ (h₂.const_mul _),integral_const_mul,h.clock.total]
  have h₃ := (norm_nonneg _).trans ha
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left (clock_bound hd h.clock_bound h.interval)
    (by positivity : 0 ≤ δ*e)).trans ?_
  rw [show δ*e*(2*C/δ) = 2*C*e by field_simp]
  exact mul_le_of_le_one_right (by positivity) he

end Flows.Billiards3D.Front.Rotation.Transport

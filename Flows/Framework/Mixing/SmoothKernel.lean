module

public import Flows.Framework.Mixing.Main
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Smooth kernels for thickened plaques -/

@[expose] public section
open MeasureTheory Set Filter Function Real
open scoped Topology NNReal
namespace Flows.Framework.Thickening
noncomputable section
variable {χ k : ℝ → ℝ} {δ ξ B K : ℝ}

/-- Dilation preserving the integral.
Rescale the height and divide the density by the same factor. -/
def scaled (χ : ℝ → ℝ) (δ s : ℝ) := δ⁻¹ * χ (s/δ)

/-- Uniform bounds on the unit kernel.
Bound the function and its derivative on the closed unit interval.
Both vanish outside that interval. -/
theorem kernel_bounds (hc : ContDiff ℝ 1 χ) (hs : ∀ s, 1 < |s| → χ s = 0) :
    ∃ B : ℝ, 1 ≤ B ∧ (∀ s, |χ s| ≤ B) ∧ ∀ s t, |χ s-χ t| ≤ B*|s-t| := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hc.continuous.continuousOn
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) (hc.continuous_deriv le_rfl).continuousOn
  let B := max 1 (max C D)
  have hB : 1 ≤ B := le_max_left _ _
  have hp : 0 ≤ B := zero_le_one.trans hB
  have hl : LipschitzWith ‖B‖₊ χ := by
    apply lipschitzWith_of_nnNorm_deriv_le (hc.differentiable one_ne_zero)
    intro s
    rw [← NNReal.coe_le_coe,coe_nnNorm,coe_nnNorm,Real.norm_eq_abs B,abs_of_nonneg hp]
    by_cases h : |s| ≤ 1
    · exact (hD s (abs_le.mp h)).trans ((le_max_right _ _).trans (le_max_right _ _))
    have he : χ =ᶠ[𝓝 s] fun _ => 0 :=
      (continuous_abs.continuousAt.eventually (lt_mem_nhds (not_le.mp h))).mono fun x hx => hs x hx
    simpa [he.deriv_eq] using hp
  refine ⟨B,hB,fun s => ?_,fun s t => by simpa [Real.dist_eq,Real.norm_eq_abs,abs_of_nonneg hp] using hl.dist_le_mul s t⟩
  by_cases h : |s| ≤ 1
  · rw [← Real.norm_eq_abs]
    exact (hC s (abs_le.mp h)).trans ((le_max_left _ _).trans (le_max_right _ _))
  simpa [hs s (not_le.mp h)] using hp

/-- Square integral from a majorant.
Use a uniform bound for one factor and an integrable
majorant for the other. -/
theorem majorized_height {m : ℝ → ℝ} (hk : Measurable k) (hm : Integrable m)
    (hu : ∀ s, |k s| ≤ m s) (hb : ∀ s, |k s| ≤ B)
    (hK : 0 ≤ K) (h : B * (∫ s, m s) ≤ K^2) : HeightBound k K := by
  have he (s) : k s ^ 2 ≤ B * m s := by
    rw [← sq_abs,sq]
    exact mul_le_mul (hb s) (hu s) (abs_nonneg _) ((abs_nonneg _).trans (hb s))
  have hi := (hm.const_mul B).mono_nonneg (hk.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ he)
  refine ⟨hK,hi,(integral_mono hi (hm.const_mul _) he).trans ?_⟩
  rwa [integral_const_mul]

/-- Translation after dilation.
Interpolate the uniform and Lipschitz bounds at the
scale of the dilated support. -/
theorem scaled_sub (hd : 0 < δ) (hx : 0 < ξ) (hx' : ξ ≤ 1/2)
    (hb : ∀ s, |χ s| ≤ B) (hl : ∀ s t, |χ s-χ t| ≤ B*|s-t|) (s v : ℝ) :
    |scaled χ δ s - scaled χ δ (s-v)| ≤ 2*B*δ⁻¹*(|v|/δ)^(2*ξ) := by
  have hp := (abs_nonneg _).trans (hb s)
  unfold scaled
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hd)]
  have hu : |χ (s/δ)-χ ((s-v)/δ)| ≤ 2*B*(min δ |v| / δ) := by
    rcases le_total δ |v| with h | h
    · rw [min_eq_left h,div_self hd.ne',mul_one,two_mul]
      exact (abs_sub _ _).trans (add_le_add (hb _) (hb _))
    rw [min_eq_right h]
    refine (hl _ _).trans ?_
    rw [← sub_div,sub_sub_cancel,abs_div,abs_of_pos hd]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hi : min δ |v| / δ ≤ (|v|/δ)^(2*ξ) :=
    (div_le_iff₀' hd).mpr (interpolate hd hx hx' v)
  exact (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hi (by positivity)))
    (inv_pos.mpr hd).le).trans_eq (by ring)

/-- Squared cost of the kernel.
A translation by the support radius cancels the extra
power of that radius in the norm. -/
theorem kernel_square (hd : 0 < δ) (B ξ v : ℝ) :
    (2*B*δ^(-(1/2:ℝ)-ξ)*|v|^ξ)^2 = 4*B^2*δ⁻¹*(|v|/δ)^(2*ξ) := by
  rw [sub_eq_add_neg,Real.rpow_add hd,Real.rpow_neg hd.le,Real.rpow_neg hd.le,
    ← Real.sqrt_eq_rpow,mul_comm (2:ℝ) ξ,Real.rpow_mul (by positivity),Real.rpow_two,
    Real.div_rpow (abs_nonneg _) hd.le]
  simp only [mul_pow,inv_pow,sq_sqrt hd.le,div_eq_mul_inv]
  ring

/-- For Corollary 10.4. Smooth height kernel.
The constant can be chosen before the translation exponent
and the radius. One continuous derivative suffices. -/
theorem smooth_kernel (hc : ContDiff ℝ 1 χ) (hn : ∀ s, 0 ≤ χ s)
    (hs : ∀ s, 1 < |s| → χ s = 0) (hm : (∫ s, χ s) = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ξ : ℝ, 0 < δ → δ ≤ 1 → 0 < ξ → ξ ≤ 1/2 →
      Kernel (scaled χ δ) δ ξ (C*δ^(-(1/2:ℝ)-ξ)) := by
  obtain ⟨B,hB,hb,hl⟩ := kernel_bounds hc hs
  have hp : B ≤ B^2 := by nlinarith
  have hB' := zero_lt_one.trans_le hB
  refine ⟨2*B,by positivity,?_⟩
  intro δ ξ hd hd' hx hx'
  have he : (∫ s, scaled χ δ s) = 1 := by
    unfold scaled
    rw [integral_const_mul,Measure.integral_comp_div,hm,smul_eq_mul,abs_of_pos hd,
      mul_one,inv_mul_cancel₀ hd.ne']
  have hi : Integrable (scaled χ δ) := by
    by_contra hn'
    exact zero_ne_one ((integral_undef hn').symm.trans he)
  have h (s) : 0 ≤ scaled χ δ s := mul_nonneg (inv_pos.mpr hd).le (hn _)
  have h' : Measurable (scaled χ δ) :=
    measurable_const.mul (hc.continuous.measurable.comp (measurable_id.div_const _))
  refine ⟨h',h,?_,hi,he,?_,?_⟩
  · intro s hs'
    unfold scaled
    rw [hs _ (by rw [abs_div,abs_of_pos hd]; exact (one_lt_div hd).mpr hs'),mul_zero]
  · refine majorized_height h' hi (fun s => (abs_of_nonneg (h s)).le)
      (B := δ⁻¹*B) (fun s => ?_) (by positivity) ?_
    · rw [scaled,abs_mul,abs_of_pos (inv_pos.mpr hd)]
      exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
    have hi' := kernel_square hd B ξ 1
    rw [abs_one,one_rpow,mul_one] at hi'
    rw [he,mul_one,hi']
    have hu := Real.one_le_rpow ((one_le_div hd).mpr hd') (show 0 ≤ 2*ξ by positivity)
    exact (show δ⁻¹*B ≤ 4*B^2*δ⁻¹ by nlinarith [mul_le_mul_of_nonneg_left hp (inv_pos.mpr hd).le]).trans (le_mul_of_one_le_right (by positivity) hu)
  intro v _
  have hj := hi.comp_sub_right v
  refine majorized_height (h'.sub (h'.comp (measurable_id.sub measurable_const)))
    (hi.add hj) (fun s => (abs_sub _ _).trans_eq (by
      simp only [Pi.add_apply,abs_of_nonneg (h _)]))
    (fun s => scaled_sub hd hx hx' hb hl s v) (by positivity) ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_sub_right_eq_self,he,kernel_square hd]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 4 by norm_num))
      (inv_pos.mpr hd).le) (show 0 ≤ (|v|/δ)^(2*ξ) by positivity))
  ring

end
end Flows.Framework.Thickening

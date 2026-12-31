import Flows.Billiards3D.Landing.HeirPartitionPlane

/-! # Rescaling a compactly supported smooth kernel -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {f : X → ℝ} {d : ℕ} {r : ℝ}

/-- Normalized dilate. -/
def dilate (f : X → ℝ) (d : ℕ) (r : ℝ) (z x : X) :=
  (r^d)⁻¹ * f (r⁻¹ • (x-z))

/-- Mass of a normalized dilate. -/
theorem unit [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    (hf : ContDiff ℝ ∞ f) (hn : ∀ x, 0 ≤ f x)
    (hi : (∫ x, f x) = 1) (hd : Module.finrank ℝ X = d) (hr : 0 < r) (z : X) :
    UnitWeight (dilate f d r z) := by
  refine ⟨measurable_const.mul (hf.continuous.measurable.comp
    (measurable_const.smul (measurable_id.sub measurable_const))),
    fun x => mul_nonneg (by positivity) (hn _),?_⟩
  unfold dilate
  rw [integral_const_mul,integral_sub_right_eq_self (fun x => f (r⁻¹ • x)),
    Measure.integral_comp_smul_of_nonneg volume f r⁻¹ (hR := by positivity),hi,hd,
    inv_pow,inv_inv,smul_eq_mul,mul_one,inv_mul_cancel₀ (by positivity)]

omit [FiniteDimensional ℝ X] in
/-- Support under translation and dilation. -/
theorem support (hf : ∀ x, f x ≠ 0 → ‖x‖ < 2) (hr : 0 < r) {x z : X}
    (hx : dilate f d r z x ≠ 0) : dist x z < 2*r := by
  have hh := hf _ (mul_ne_zero_iff.mp hx).2
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹),inv_mul_eq_div,
    div_lt_iff₀ hr,← dist_eq_norm] at hh
  exact hh

/-- Scale dependence of the Lipschitz bound. -/
theorem control (hf : ContDiff ℝ ∞ f) (hs : ∀ x, f x ≠ 0 → ‖x‖ < 2) :
    ∃ C > 0, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : X,
      HolderControl (dilate f d (δ/2) z) 1 (C/δ^(d+1)) := by
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 2) fun x hx => by simpa using (hs x hx).le
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by simp)
  let L := max (max B (K:ℝ)) 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨L*2^(d+1),by positivity,?_⟩
  intro δ hd hδ z
  let r := δ/2
  have hr : 0 < r := by unfold r; positivity
  have he : L*2^(d+1)/δ^(d+1) = (r^d)⁻¹*(L*r⁻¹) := by
    unfold r
    rw [← div_div_eq_mul_div, div_pow]
    field_simp
    simp only [pow_succ]
    ring
  rw [he]
  refine ⟨by positivity,fun x => ?_,fun x y => ?_⟩
  · rw [dilate,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (r^d)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (hB _).trans (((le_max_left _ _).trans (le_max_left _ _)).trans
      (le_mul_of_one_le_right hL.le (one_le_inv₀ hr |>.mpr (by unfold r; linarith))))
  rw [dilate,dilate,← mul_sub,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (r^d)⁻¹),
    Real.rpow_one,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← dist_eq_norm]
  refine (hK.dist_le_mul _ _).trans ?_
  rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹),← dist_eq_norm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)) dist_nonneg

end Flows.Billiards3D.Front.Rotation.Partition

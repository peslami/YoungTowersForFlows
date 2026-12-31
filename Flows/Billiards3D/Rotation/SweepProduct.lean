import Flows.Billiards3D.Rotation.SweepPhase

/-! # Products of normalized plane, tilt and time densities -/

open Billiard3D MeasureTheory Set Metric Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {U : Type} [MeasureSpace U] {m : U → ℝ}

/-- Nonnegative normalized weight. -/
structure UnitWeight (m : U → ℝ) : Prop where
  meas : Measurable m
  nonneg : ∀ u, 0 ≤ m u
  total : ∫ u, m u = 1

/-- Weighted volume. -/
def weightedVolume (m : U → ℝ) := volume.withDensity fun u => ENNReal.ofReal (m u)

/-- Unit mass. -/
theorem UnitWeight.measure (hm : UnitWeight m) : weightedVolume m univ = 1 := by
  have hi : Integrable m := Integrable.of_integral_ne_zero (by rw [hm.total]; norm_num)
  rw [weightedVolume,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hm.nonneg),
    hm.total,ENNReal.ofReal_one]

/-- Integrate the density explicitly. -/
theorem UnitWeight.integrate (hm : UnitWeight m) (f : U → ℝ) :
    ∫ x, f x ∂weightedVolume m = ∫ x, m x * f x := by
  rw [weightedVolume,integral_withDensity_eq_integral_toReal_smul hm.meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [ENNReal.toReal_ofReal (hm.nonneg x),smul_eq_mul])

/-- Variation of a nonnegative product. -/
theorem product_gap {x x' y y' z z' A B C d e f : ℝ}
    (hx : x ∈ Icc 0 A) (hx' : x' ∈ Icc 0 A) (hy : y ∈ Icc 0 B) (hy' : y' ∈ Icc 0 B)
    (hz : z ∈ Icc 0 C)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hu : x-x' ≤ A*d) (hv : y-y' ≤ B*e) (hw : z-z' ≤ C*f) :
    x*y*z-x'*y'*z' ≤ A*B*C*(d+e+f) := by
  have hA := hx.1.trans hx.2
  have hB := hy.1.trans hy.2
  have h₁ := mul_le_mul_of_nonneg_right hu (mul_nonneg hy.1 hz.1)
  have h₂ := mul_le_mul_of_nonneg_right hv (mul_nonneg hx'.1 hz.1)
  have h₃ := mul_le_mul_of_nonneg_right hw (mul_nonneg hx'.1 hy'.1)
  linarith only [h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hy.2 hz.2 hz.1 hB) (mul_nonneg hA hd)),
    h₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul hx'.2 hz.2 hz.1 hA) (mul_nonneg hB he)),
    h₃.trans (mul_le_mul_of_nonneg_left (mul_le_mul hx'.2 hy'.2 hy'.1 hA) (mul_nonneg (hz.1.trans hz.2) hf))]

/-- The incoming product weight. -/
theorem incoming_product {m ψ : E2 → ℝ} {κ : ℝ → ℝ} {A B C δ e : ℝ} {z : E2}
    (hm : UnitWeight m) (hp : UnitWeight ψ) (hk : UnitWeight κ)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h₁ : HolderControl m 1 A) (h₂ : HolderControl ψ 1 B) (h₃ : HolderControl κ 1 C)
    (hδ : δ ≤ 1/4) (he : e ≤ 1/4)
    (hu : ∀ u, m u ≠ 0 → u ∈ ball z δ)
    (ha : ∀ a, ψ a ≠ 0 → ‖a‖ ≤ e) (ht : ∀ s, κ s ≠ 0 → |s| ≤ δ) :
    IncomingWeight z δ e (A*B*C) (fun u a s => m u*ψ a*κ s) := by
  have b {Y : Type} [NormedAddCommGroup Y] {f : Y → ℝ} {D : ℝ}
      (h : HolderControl f 1 D) (hn : ∀ x, 0 ≤ f x) (x : Y) : f x ∈ Icc 0 D :=
    ⟨hn x,(le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h.bound x)⟩
  have d {Y : Type} [NormedAddCommGroup Y] {f : Y → ℝ} {D : ℝ}
      (h : HolderControl f 1 D) (x y : Y) : f x-f y ≤ D*‖x-y‖ := by
    have hv := h.variation x y
    rw [Real.norm_eq_abs,Real.rpow_one,dist_eq_norm] at hv
    exact (le_abs_self _).trans hv
  have bm := b h₁ hm.nonneg
  have bp := b h₂ hp.nonneg
  have bk := b h₃ hk.nonneg
  refine ⟨by positivity,hδ,he,fun u a s => ?_,fun u a s h => ?_,fun u a s u' a' s' => ?_⟩
  · exact ⟨mul_nonneg (mul_nonneg (bm u).1 (bp a).1) (bk s).1,
      mul_le_mul (mul_le_mul (bm u).2 (bp a).2 (bp a).1 hA.le) (bk s).2 (bk s).1 (by positivity)⟩
  · exact ⟨hu _ (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
      ha _ (right_ne_zero_of_mul (left_ne_zero_of_mul h)),ht _ (right_ne_zero_of_mul h)⟩
  · exact product_gap (bm u) (bm u') (bp a) (bp a') (bk s)
      (norm_nonneg _) (norm_nonneg _) (abs_nonneg _) (d h₁ u u') (d h₂ a a')
      (by simpa only [Real.norm_eq_abs] using d h₃ s s')

end Flows.Billiards3D.Front.Rotation

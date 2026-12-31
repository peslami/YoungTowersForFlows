import Flows.Billiards3D.Rotation.SmoothBlend

/-! # Gluing angular derivative estimates -/

open Billiard3D MeasureTheory Set Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Smoothing
open Rotation
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {K : Set J} {M : ℝ} {φ : J → ℝ}

variable {U V : Set J} {ε : ℝ}

/-- Approximation on a region of the compact set. -/
def Good (K : Set J) (φ : J → ℝ) (M : ℝ) (V : Set J) :=
  ∀ ε : ℝ, 0 < ε → ∃ H : J → ℝ, ContDiff ℝ 1 H ∧ HasCompactSupport H ∧
    (∀ x ∈ K, FlatAt H x) ∧ ∀ x ∈ K, x ∈ V →
      |φ x - H x| ≤ ε ∧ ∀ a, |angularTest H x a| ≤ (M+ε)*‖a‖

/-- Adding one chart.
Choose the approximation accuracy after bounding the cutoff derivative. -/
theorem Patch.glue (p : Patch K φ M U) (hv : Good K φ M V) : Good K φ M (U ∪ V) := by
  intro ε he
  obtain ⟨C,hc⟩ := ContDiff.lipschitzWith_of_hasCompactSupport p.compact p.smooth one_ne_zero
  let δ := ε/(1+2*C:ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have heq : δ + C*(δ+δ) = ε := by
    rw [show δ + C*(δ+δ) = δ*(1+2*C) by ring]
    exact div_mul_cancel₀ _ (by positivity)
  have hle : δ ≤ ε := heq ▸ le_add_of_nonneg_right (by positivity)
  obtain ⟨H,hH,hf,ha⟩ := p.approx δ hd
  obtain ⟨G,hG,hk,hg,hb⟩ := hv δ hd
  refine ⟨blend p.b H G,(p.smooth.mul hH).add ((contDiff_const.sub p.smooth).mul hG),
    HasCompactSupport.add p.compact.mul_right hk.mul_left,?_,?_⟩
  · intro x hx
    have h₁ := p.flat x hx
    have h₂ := hf x
    have h₃ := hg x hx
    unfold FlatAt at *
    rw [blend_deriv p.smooth hH hG,h₁,h₂,h₃]
    ring
  intro x hx hu
  have hb' (hn : p.b x ≠ 1) := hb x hx (hu.resolve_left fun h => hn (p.one x h))
  constructor
  · rw [show φ x - blend p.b H G x = p.b x * (φ x-H x) + (1-p.b x)*(φ x-G x) by
      unfold blend;ring]
    exact (weighted (p.range x) (fun h => (ha x hx h).1) (fun h => (hb' h).1)).trans hle
  intro a
  rw [angularTest,blend_deriv p.smooth hH hG]
  refine (abs_add_le _ _).trans ((add_le_add (d := C*‖a‖*(δ+δ))
    (b := (M+δ)*‖a‖) ?_ ?_).trans_eq ?_)
  · exact weighted (p.range x) (fun h => ((ha x hx h).2 a).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le) (norm_nonneg _)))
      (fun h => (hb' h).2 a)
  · by_cases he' : p.b x = 0 ∨ p.b x = 1
    · rw [endpoint p.range he']
      simp only [zero_apply,zero_mul,abs_zero]
      positivity
    push Not at he'
    rw [abs_mul]
    apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
    · rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (norm_fderiv_le_of_lipschitz ℝ hc) ?_ (norm_nonneg _) (by positivity))
      simp [Prod.norm_def]
    exact (abs_sub_le _ (φ x) _).trans (add_le_add
      ((abs_sub_comm _ _).trans_le (ha x hx he'.1).1) (hb' he'.2).1)
  · rw [← heq]
    ring

end Flows.Billiards3D.Front.Smoothing

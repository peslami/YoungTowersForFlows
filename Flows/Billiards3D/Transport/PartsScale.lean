import Flows.Billiards3D.Transport.PartsDensity
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Boundary values and scale dependence of the signed correction -/

open Billiard3D MeasureTheory Set
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
namespace Chart

variable {ρ j p c η : E2 → ℝ} {Y : Fin 2 → E2 → ℝ} {v : Fin 2 → E2}
  {x : E2} {C J E R : ℝ}


/-- Zero of the retained multiplier.
The term differentiating the initial weight and the cutoffs
together vanishes even at a boundary point of their support. -/
theorem component_zero (hj : DifferentiableAt ℝ j x) (hc : DifferentiableAt ℝ (p*c) x)
    (hn : ∀ u, 0 ≤ j u*(p u*c u)) (hz : j x*(p x*c x) = 0)
    (ρ : E2 → ℝ) (Y : Fin 2 → E2 → ℝ) (v : Fin 2 → E2) (i : Fin 2) :
    component ρ j p c Y v x i = 0 := by
  have h : IsLocalMin (j*(p*c)) x := by
    filter_upwards with u
    exact hz.le.trans (hn u)
  have he := congrArg (fun f : E2 →L[ℝ] ℝ => f (v i)) h.fderiv_eq_zero
  rw [fderiv_mul hj hc] at he
  simp only [add_apply,smul_apply,Pi.mul_apply,smul_eq_mul,zero_apply] at he
  rw [component,hz,mul_zero,zero_add,zero_mul,add_zero,
    mul_comm (fderiv ℝ j x (v i)),add_comm,he,zero_mul]

/-- Uniform density including inactive points. -/
theorem all_points (hj : DifferentiableAt ℝ j x) (hc : DifferentiableAt ℝ (p*c) x)
    (hn : ∀ u, 0 ≤ j u*(p u*c u))
    (hb : j x*(p x*c x) ≠ 0 → Bounds ρ j p c Y v x C J E R)
    (hη : |p x*η x| ≤ C*E*R) (h₁ : |j x| ≤ J)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hR : 0 ≤ R) :
    |coefficient ρ j p c η Y v x| ≤ (7*C+2)*J*E*R := by
  by_cases hz : j x*(p x*c x) = 0
  · simp only [coefficient,component_zero hj hc hn hz,Finset.sum_const_zero,sub_zero,abs_mul (j x)]
    have hJ := (abs_nonneg _).trans h₁
    refine (mul_le_mul h₁ hη (abs_nonneg _) hJ).trans ?_
    nlinarith only [mul_nonneg (show 0 ≤ 6*C+2 by positivity)
      (show 0 ≤ J*E*R by positivity)]
  exact coefficient_bound (hb hz) hη

/-- Geometric decay after the choice of width. -/
theorem scale_identity {δ e L θ : ℝ} (hd : 0 < δ) (he : 0 < e) (ht : 0 < θ) (k : ℕ) :
    (e*L^k)*(Real.sqrt (e*δ)*θ^k)⁻¹ =
      Real.sqrt (e/δ)*(L/θ)^k := by
  rw [Real.sqrt_mul he.le,Real.sqrt_div he.le,div_pow]
  have hs := Real.sq_sqrt he.le
  field_simp
  ring_nf
  rw [hs,mul_comm]

end Chart
end Flows.Billiards3D.Front.Rotation

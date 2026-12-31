import Flows.Billiards3D.Transport.StartVariation

/-! # Integration by parts at fixed plane foot and tilt -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

local notation "J" => (E3 × E3) × ℝ
variable {F : Plane} {a z u : E2} {l s : ℝ} {τ : E2 → ℝ} {g : E2 → E2}
  {H : J → ℝ} {κ : ℝ → ℝ}


/-- The signed time error from differentiating the arrival. -/
theorem clock_parts (hh : ContDiff ℝ 1 H) (hk : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ) :
    (∫ s, κ s * clockTest H (start F τ g z a u l s)) =
      -∫ s, deriv κ s * H (start F τ g z a u l s) := by
  let f := fun s => H (start F τ g z a u l s)
  let v := fun s => clockTest H (start F τ g z a u l s)
  have hs : Continuous (start F τ g z a u l) := by unfold start; fun_prop
  have hf : Continuous f := hh.continuous.comp hs
  have hv : Continuous v := ((hh.continuous_fderiv one_ne_zero).comp hs).clm_apply continuous_const
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := κ) (u' := deriv κ) (v := f) (v' := v)
    (fun s _ => (hk.differentiable one_ne_zero s).hasDerivAt) (fun _ _ => offset_deriv hh)
    ((hk.continuous.mul hv).integrable_of_hasCompactSupport hc.mul_right)
    (((hk.continuous_deriv le_rfl).mul hf).integrable_of_hasCompactSupport hc.deriv.mul_right)
    ((hk.continuous.mul hf).integrable_of_hasCompactSupport hc.mul_right)

/-- The weighted derivative at a fixed tilt. -/
theorem fixed_tilt (hh : ContDiff ℝ 1 H) (hk : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ) :
    (∫ s, κ s * (angularTest H (start F τ g z a u l s) (vertical F g a l u) +
      ⟪a,u-z⟫ * clockTest H (start F τ g z a u l s))) =
    (∫ s, κ s * angularTest H (start F τ g z a u l s) (vertical F g a l u)) +
    (∫ s, (-⟪a,u-z⟫ * deriv κ s) * H (start F τ g z a u l s)) := by
  have hs : Continuous (start F τ g z a u l) := by unfold start; fun_prop
  have hd := (hh.continuous_fderiv one_ne_zero).comp hs
  have h₁ : Integrable (fun s => κ s * angularTest H (start F τ g z a u l s) (vertical F g a l u)) :=
    (hk.continuous.mul (hd.clm_apply continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  have h₂ : Integrable (fun s => κ s * clockTest H (start F τ g z a u l s)) :=
    (hk.continuous.mul (hd.clm_apply continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  simp_rw [mul_add,mul_left_comm (κ _) ⟪a,u-z⟫,mul_assoc (-⟪a,u-z⟫)]
  rw [integral_add h₁ (h₂.const_mul _),integral_const_mul,clock_parts hh hk hc,
    integral_const_mul,neg_mul,mul_neg]

end Flows.Billiards3D.Front.Rotation

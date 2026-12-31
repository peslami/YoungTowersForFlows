module

public import Flows.Framework.Mixing.PlaqueRate

/-! # Integrating the plaque estimate over labels -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}
universe v
variable [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {T : YoungStructure ψ X Y ι} {σ : SignedMeasure M} {C A a c δ : ℝ}
variable {μ : Measure M} {P d q t : ℝ} {g : M → ℝ}
namespace LandingApprox
variable (D : LandingApprox.{v} T σ C A a c α R δ)

/-- Label integral of the profile mass. The
constant test removes all dependence on the delay. -/
theorem integrable_mass : Integrable (fun b => (D.U.profile b).mass T.ν) D.m := by
  apply (D.integrable (FlowTest.one ψ) 0).congr
  exact Eventually.of_forall fun b => by simp [ProfileFamily.delayed,Profile.observe,Profile.mass]

/-- Integrated delayed error. One factor of the
scale bound comes from profile regularity and one from the
delay integral. The decay rate must be at most both rates. -/
theorem delayed_error (h : PlaqueRate T μ α R P d) (hm : μ univ = 1)
    (hq : 0 < q) (hd : q ≤ d) (hc : q ≤ c) (hg : FlowTest ψ L g) (t : ℝ) :
    |(∫ b, D.U.delayed ψ T.u T.ν t g b ∂D.m) -
      (∫ b, (D.U.profile b).mass T.ν ∂D.m) * (∫ x, g x ∂μ)| ≤
      max P (2*(1+2*R)) * (C * δ ^ (-A))^2 * L * Real.exp (-q*t) := by
  let K := C * δ ^ (-A)
  let E := max P (2*(1+2*R)) * K * L * Real.exp (-q*t)
  obtain ⟨b₀,_⟩ := nonempty_of_measure_ne_zero (D.mass.trans_ne one_ne_zero)
  have hk : 0 < K := (D.regular b₀).constant
  have hr := (D.regular b₀).radius
  have hl := hg.constant
  have he : 0 ≤ E := by unfold E; positivity
  rw [← integral_mul_const,← integral_sub (D.integrable hg t) (D.integrable_mass.mul_const _),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono ((D.integrable hg t).sub (D.integrable_mass.mul_const _)).norm
    (D.finite.const_mul E) ?_).trans ?_
  · intro b
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    refine (h.all_times hm hq hd (D.regular b) hg (t-D.U.delay b)).trans ?_
    rw [show -q*(t-D.U.delay b) = -q*t + q*D.U.delay b by ring,Real.exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hc (D.U.nonneg b))) he
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left D.delay he).trans_eq ?_
    unfold E K
    ring

include D in
/-- Landing at one scale. The approximation and
mass errors together cost twice the original error bound. -/
theorem scale_error (h : PlaqueRate T μ α R P d) (hm : μ univ = 1)
    (hq : 0 < q) (hd : q ≤ d) (hc : q ≤ c) (hg : FlowTest ψ L g)
    (ht : C * Real.log (1/δ) + C ≤ t) :
    |signedTest σ (g ∘ ψ.act t) - σ univ * (∫ x, g x ∂μ)| ≤
      2*C*L*δ^a + max P (2*(1+2*R)) * (C * δ ^ (-A))^2 * L * Real.exp (-q*t) := by
  let I := ∫ x, g x ∂μ
  let U := ∫ b, (D.U.profile b).mass T.ν ∂D.m
  let V := ∫ b, D.U.delayed ψ T.u T.ν t g b ∂D.m
  have h₁ : |signedTest σ (g ∘ ψ.act t) - V| ≤ C*L*δ^a := D.estimate _ _ hg t ht
  have h₂ : |V - U * I| ≤ _ := D.delayed_error h hm hq hd hc hg t
  have hu : |σ univ - U| ≤ C*δ^a := D.mass_error
  have h₃ : |U*I - σ univ*I| ≤ C*L*δ^a := by
    rw [← sub_mul,abs_mul,abs_sub_comm,mul_right_comm C]
    exact mul_le_mul hu ((hg.mean hm).trans hg.constant) (abs_nonneg _)
      ((abs_nonneg _).trans hu)
  refine (abs_sub_le _ V _).trans ((add_le_add h₁ ((abs_sub_le V (U*I) _).trans
    (add_le_add h₂ h₃))).trans_eq ?_)
  ring

end LandingApprox
end Flows.Framework

module

public import Flows.Framework.Mixing.ScalarPair
public import Flows.Framework.Mixing.Thickened

/-! # Complex observables on thickened plaques -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
noncomputable section

/-- Integral against a real weight.
A bounded measurable complex test passes to both real coordinates. -/
theorem weighted_parts {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} {g : X → ℂ} {L : ℝ} (hu : Integrable u μ)
    (hm : Measurable g) (hg : ∀ x, ‖g x‖ ≤ L) :
    let a := ∫ x, (u x : ℂ) * g x ∂μ
    ‖a‖ ≤ (∫ x, |u x| ∂μ) * L ∧
    a.re = (∫ x, u x * (g x).re ∂μ) ∧ a.im = (∫ x, u x * (g x).im ∂μ) := by
  have hi : Integrable (fun x => (u x : ℂ) * g x) μ :=
    (hu.ofReal (𝕜 := ℂ)).mul_bdd hm.aestronglyMeasurable (.of_forall hg)
  refine ⟨?_,?_⟩
  · rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (hu.abs.mul_const L)
    refine .of_forall fun x => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)
  simpa [Complex.mul_re,Complex.mul_im] using integral_parts hi

namespace Thickening
variable {M : Type*} [MeasurableSpace M] {ψ : BorelFlow M} {δ ξ K L : ℝ}
    {k : ℝ → ℝ} {g : M → ℂ}

/-- Complex height average. -/
def complexAverage (ψ : BorelFlow M) (k : ℝ → ℝ) (g : M → ℂ) (t : ℝ) (p : M) :=
  ∫ s : ℝ, (k s : ℂ) * g (ψ.act (t+s) p)

/-- Borel average. -/
theorem Kernel.complex_measurable (hk : Kernel k δ ξ K) (hm : Measurable g) (t : ℝ) :
    Measurable (complexAverage ψ k g t) := by
  have he : Measurable fun p : M × ℝ => (k p.2 : ℂ) * g (ψ.act (t+p.2) p.1) :=
    (Complex.continuous_ofReal.measurable.comp (hk.measurable.comp measurable_snd)).mul
      (hm.comp (ψ.measurable.comp ((measurable_const.add measurable_snd).prodMk measurable_fst)))
  exact he.stronglyMeasurable.integral_prod_right'.measurable

/-- Bound and components of the complex height average. -/
theorem Kernel.complex_parts (hk : Kernel k δ ξ K) (hm : Measurable g) (hg : ∀ x, ‖g x‖ ≤ L)
    (t : ℝ) (p : M) :
    ‖complexAverage ψ k g t p‖ ≤ L ∧
    (complexAverage ψ k g t p).re = average ψ k (fun x => (g x).re) t p ∧
    (complexAverage ψ k g t p).im = average ψ k (fun x => (g x).im) t p := by
  have hi := weighted_parts hk.integral (g := fun s => g (ψ.act (t+s) p))
    (hm.comp (ψ.measurable.comp ((measurable_const.add measurable_id).prodMk measurable_const)))
    (fun _ => hg _)
  simpa only [complexAverage,average,abs_of_nonneg (hk.nonneg _),hk.mass,one_mul] using hi

end Thickening
end
end Flows.Framework

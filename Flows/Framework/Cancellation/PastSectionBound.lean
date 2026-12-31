module

public import Flows.Framework.Cancellation.ShortReady

/-! # Joint integral from square estimates at fixed pasts -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
noncomputable section

/-- Weighted integral at a fixed past.
Apply the normalized square estimate over the future measure
after bounding the square of the density by a constant. -/
theorem density_section {f : X → ℝ} {L b : ℝ} (y : ℕ → ι) (hL : 0 ≤ L)
    (hh : ∀ x, 0 ≤ V.E.H x y ∧ V.E.H x y ≤ L)
    (hi : Integrable (fun x => f x ^ 2) T.ν) (hb : (∫ x, f x ^ 2 ∂T.ν) ≤ b^2) :
    |∫ x, V.E.H x y * f x ∂T.ν| ≤ L * |b| := by
  have hm : Measurable (fun x => V.E.H x y) :=
    V.E.measurable.comp (measurable_id.prodMk measurable_const)
  have hu (x) : (V.E.H x y * f x)^2 ≤ L^2 * f x ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hh x).1 (hh x).2 _) (sq_nonneg _)
  have hj : Integrable (fun x => (V.E.H x y * f x)^2) T.ν := by
    simp only [mul_pow]
    refine (hi.const_mul (L^2)).mono'
      ((hm.pow_const (2 : ℕ)).aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity),← mul_pow]
    exact hu x
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_abs]
  refine (height_mean_square T.mass _ hj).trans
    ((integral_mono hj (hi.const_mul (L^2)) hu).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

/-- Joint estimate from past sections.
Disintegrate the joint density with the past coordinate outermost.
The constant depends only on the uniform bound for this density. -/
theorem past_section_bound :
    ∃ L : ℝ, 0 < L ∧ ∀ {F : X × (ℕ → ι) → ℝ}, Integrable F V.E.m →
      ∀ {B : (ℕ → ι) → ℝ}, Integrable B V.E.m.snd →
      (∀ y, Integrable (fun x => F (x,y)^2) T.ν ∧ (∫ x, F (x,y)^2 ∂T.ν) ≤ B y ^ 2) →
      |∫ p, F p ∂V.E.m| ≤ L * (∫ y, |B y| ∂V.E.m.snd) := by
  obtain ⟨L,hL,h⟩ := V.E.bounds
  refine ⟨L,hL,?_⟩
  intro F hi B hb hs
  rw [V.integrate_joint hi,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (hb.abs.const_mul L)
    (Eventually.of_forall fun y => ?_))
  exact V.density_section y hL.le
    (fun x => ⟨(inv_pos.mpr hL).le.trans (h x y).1,(h x y).2⟩) (hs y).1 (hs y).2

end
end Flows.Framework.YoungStructure.Realization

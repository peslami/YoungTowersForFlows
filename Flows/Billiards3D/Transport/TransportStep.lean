import Flows.Billiards3D.Transport.TransportBounds

/-! # One step of the observation recurrence -/

open Billiard3D MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

namespace Transport
variable {U : Type} [MeasurableSpace U] {μ : Measure U}
  {r q θ A B C : ℝ} {χ : ℕ → U → ℝ} {d z : ℕ → U → ℝ → ℝ}



/-- Observation of a signed weight. -/
def read (μ : Measure U) (f h : U → ℝ → ℝ) :=
  ∫ u, ∫ s, f u s * h u s ∂volume ∂μ

/-- Variation tested immediately before the next collision. -/
def localTerm (μ : Measure U) (χ : U → ℝ) (d g h : U → ℝ → ℝ) :=
  ∫ u, ∫ s, χ u*d u s * (g u s-h u s) ∂volume ∂μ

/-- Integrability of a tested weight. -/
theorem tested {f g : U → ℝ → ℝ}
    (hi : Integrable (Function.uncurry f) (μ.prod volume))
    (hm : Measurable (Function.uncurry g)) (hg : ∀ u s, |g u s| ≤ 1) :
    Integrable (fun x : U × ℝ => f x.1 x.2*g x.1 x.2) (μ.prod volume) := by
  refine hi.mono (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs,abs_mul,Function.uncurry]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg _ _)

/-- Recurrence on bounded tests.
Observations are already pulled back to the initial labels.
The time increment between successive observations may vary. -/
theorem Evolution.observe [SFinite μ] (H : Evolution μ χ d z r q θ A B C) (k : ℕ)
    (hd : ∀ n, Integrable (Function.uncurry (d n)) (μ.prod volume))
    (hz : Integrable (Function.uncurry (z k)) (μ.prod volume))
    (hc : Measurable (χ k)) (g h : U → ℝ → ℝ)
    (gm : Measurable (Function.uncurry g)) (hm : Measurable (Function.uncurry h))
    (hg : ∀ u s, |g u s| ≤ 1) (hh : ∀ u s, |h u s| ≤ 1) :
    read μ (d k) g = localTerm μ (χ k) (d k) g h + read μ (d (k+1)) h +
        read μ (z k) h + read μ (fun u s => (1-χ k u)*d k u s) g := by
  have hu : Integrable (fun x : U × ℝ => (1-χ k x.1)*d k x.1 x.2*g x.1 x.2)
      (μ.prod volume) := by
    refine (tested (hd k) gm hg).mono ?_ ?_
    · exact (((measurable_const.sub (hc.comp measurable_fst)).aestronglyMeasurable.mul
        (hd k).aestronglyMeasurable).mul gm.aestronglyMeasurable)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (H.range k)] with x hx
      rw [mul_assoc,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.2),Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hx.1)
  have he := H.step k
  have h₁ := tested (hd k) gm hg
  have h₂ := tested (hd (k+1)) hm hh
  have h₃ := tested hz hm hh
  unfold read localTerm
  rw [← integral_prod _ h₁,← integral_prod _ h₂,← integral_prod _ h₃,← integral_prod _ hu]
  have hi := ((h₁.sub h₂).sub h₃).sub hu
  have hl : (∫ u, ∫ s, χ k u*d k u s * (g u s-h u s) ∂volume ∂μ) =
      ∫ x, (d k x.1 x.2*g x.1 x.2 - d (k+1) x.1 x.2*h x.1 x.2 -
        z k x.1 x.2*h x.1 x.2 - (1-χ k x.1)*d k x.1 x.2*g x.1 x.2) ∂μ.prod volume := by
    erw [integral_prod _ hi]
    refine integral_congr_ae ?_
    filter_upwards [he] with u hx
    refine integral_congr_ae ?_
    filter_upwards [hx] with s hstep
    simp only [Pi.sub_apply,hstep]
    ring
  rw [hl]
  erw [integral_sub (h₁.sub h₂ |>.sub h₃) hu,integral_sub (h₁.sub h₂) h₃,
    integral_sub h₁ h₂]
  ring

end Transport
end Flows.Billiards3D.Front.Rotation

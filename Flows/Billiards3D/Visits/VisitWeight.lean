import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Lemma 20.6. Multiplication and transport of section measures -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Visits

variable {X : Type} [MeasurableSpace X] {U : Set (Measure X)}
variable {F : X → X} {g h : X → ℝ} {a b : ℝ} {m : ℕ}

/-- Normalize after multiplying by a nonnegative density. -/
def weighted (ν : Measure X) (g : X → ℝ) :=
  ENNReal.ofReal (∫ x, g x ∂ν)⁻¹ • ν.withDensity (fun x => ENNReal.ofReal (g x))

/-- A common integral bound on a class of section measures. -/
structure Bound (U : Set (Measure X)) (g : X → ℝ) (a : ℝ) : Prop where
  meas : Measurable g
  range : ∀ x, g x ∈ Icc (0:ℝ) 1
  nonneg : 0 ≤ a
  integral : ∀ ν ∈ U, (∫ x, g x ∂ν) ≤ a

/-- A recovery step after a fixed number of collisions.
The initial measure in the class determines both the normalizing
integral and the next measure. -/
structure Step (U : Set (Measure X)) (F : X → X) (g : X → ℝ) (m : ℕ) (a : ℝ) : Prop
    extends Bound U g a where
  positive : ∀ ν ∈ U, 0 < ∫ x, g x ∂ν
  recover : ∀ ν ∈ U, (weighted ν g).map F^[m] ∈ U

/-- Exact normalization identity for a continuation test. -/
theorem factor (hF : Measurable F) (hg : Step U F g m a) (hh : Measurable h)
    {ν : Measure X} (hn : ν ∈ U) :
    (∫ x, g x * h (F^[m] x) ∂ν) =
      (∫ x, g x ∂ν) * ∫ x, h x ∂(weighted ν g).map F^[m] := by
  have hp := hg.positive ν hn
  rw [integral_map (hF.iterate m).aemeasurable hh.aestronglyMeasurable,weighted,
    integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr hp).le,smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hg.meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← mul_assoc,
    mul_inv_cancel₀ hp.ne',one_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (hg.range x).1,smul_eq_mul]

/-- An initial multiplier followed by a recovered continuation. -/
theorem Step.prepend (hg : Step U F g m a) (hF : Measurable F) (hh : Bound U h b) :
    Bound U (fun x => g x * h (F^[m] x)) (a*b) := by
  refine ⟨hg.meas.mul (hh.meas.comp (hF.iterate m)),?_,mul_nonneg hg.nonneg hh.nonneg,?_⟩
  · intro x
    exact ⟨mul_nonneg (hg.range _).1 (hh.range _).1,
      (mul_le_of_le_one_right (hg.range _).1 (hh.range _).2).trans (hg.range _).2⟩
  intro ν hn
  rw [factor hF hg hh.meas hn]
  exact (mul_le_mul_of_nonneg_left (hh.integral _ (hg.recover _ hn)) (hg.positive _ hn).le).trans
    (mul_le_mul_of_nonneg_right (hg.integral _ hn) hh.nonneg)

/-- Insert a preliminary interval for decay before the multiplier.
The smaller bound is needed only after the preliminary interval. -/
theorem Step.delayed (hg : Step U F g m a) (hF : Measurable F)
    (hm : ∀ ν ∈ U, ν.map F^[m] ∈ U) {d : ℝ} (hd : 0 ≤ d)
    (he : ∀ ν ∈ U, (∫ x, g (F^[m] x) ∂ν) ≤ d) (hh : Bound U h b) :
    Bound U (fun x => g (F^[m] x) * h (F^[m+m] x)) (d*b) := by
  have hp := hg.prepend hF hh
  have eq : (fun x => g (F^[m] x) * h (F^[m+m] x)) =
      (fun x => g x * h (F^[m] x)) ∘ F^[m] := by
    ext x
    simp only [Function.comp_apply,Function.iterate_add_apply]
  rw [eq]
  refine ⟨hp.meas.comp (hF.iterate m),fun x => hp.range _,mul_nonneg hd hh.nonneg,?_⟩
  intro ν hn
  have hn' := hm ν hn
  have h' : (∫ x, g x ∂ν.map F^[m]) ≤ d := by
    rw [integral_map (hF.iterate m).aemeasurable hg.meas.aestronglyMeasurable]
    exact he ν hn
  change (∫ x, g (F^[m] x) * h (F^[m] (F^[m] x)) ∂ν) ≤ _
  rw [← integral_map (hF.iterate m).aemeasurable hp.meas.aestronglyMeasurable,
    factor hF hg hh.meas hn']
  exact (mul_le_mul_of_nonneg_left (hh.integral _ (hg.recover _ hn')) (hg.positive _ hn').le).trans
    (mul_le_mul_of_nonneg_right h' hh.nonneg)

end Flows.Billiards3D.Visits

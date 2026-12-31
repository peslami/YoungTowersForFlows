module

public import Flows.Framework.Cancellation.PastLoss

/-! # Height norms for the common part and the remainders -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
noncomputable section
variable {Z : Type*} [MeasurableSpace Z] {μ ν : Measure Z} {a : ℝ}

/-- Square of an unnormalized integral.
Normalize by total mass on the full set, then restore
the two powers of that mass. -/
theorem finite_mean_square [IsFiniteMeasure μ] {f : Z → ℝ}
    (hi : Integrable (fun z => f z ^ 2) μ) :
    (∫ z, f z ∂μ)^2 ≤ μ.real univ * ∫ z, f z ^ 2 ∂μ := by
  by_cases hz : μ univ = 0
  · have h : μ = 0 := Measure.measure_univ_eq_zero.mp hz
    simp [h]
  have hp : 0 < μ.real univ := ENNReal.toReal_pos hz (measure_ne_top μ univ)
  have he := height_mean_square (Boxes.past_mass (pos_of_ne_zero hz)) f
    (by rw [Boxes.pastMeasure,Measure.restrict_univ]
        exact hi.smul_measure (ENNReal.inv_ne_top.mpr hz))
  simp only [Boxes.pastMeasure,Measure.restrict_univ,integral_smul_measure,
    smul_eq_mul,ENNReal.toReal_inv,← measureReal_def] at he
  field_simp at he
  exact he

/-- Squared gain for a dominated integral.
When the reference measure has mass at most one, domination
gives one factor from the total mass and one from the integral. -/
theorem dominated_mean_square (hν : ν univ ≤ 1) (ha : 0 ≤ a)
    (hμ : μ ≤ ENNReal.ofReal a • ν) {f : Z → ℝ}
    (hi : Integrable (fun z => f z ^ 2) ν) :
    (∫ z, f z ∂μ)^2 ≤ a^2 * ∫ z, f z ^ 2 ∂ν := by
  have hm : μ univ ≤ ENNReal.ofReal a := (hμ univ).trans
    (show ENNReal.ofReal a * ν univ ≤ _ from mul_le_of_le_one_right (by positivity) hν)
  let _ : IsFiniteMeasure μ := ⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
  have hr : μ.real univ ≤ a :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal ha)
  have hj := hi.smul_measure (ENNReal.ofReal_ne_top (r := a))
  have hk := integral_mono_measure hμ (Eventually.of_forall fun _ => sq_nonneg _) hj
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal ha] at hk
  rw [sq a,mul_assoc]
  exact (finite_mean_square (hj.mono_measure hμ)).trans
    (mul_le_mul hr hk (integral_nonneg fun _ => sq_nonneg _) ha)

/-- Integrated remainder estimate.
The squared gain persists after integration in height.
The profile may already contain a translation depending on
the replacement past. -/
theorem dominated_height_square [IsFiniteMeasure ν] (hν : ν univ ≤ 1) (ha : 0 ≤ a)
    (hμ : μ ≤ ENNReal.ofReal a • ν) {F : Z → ℝ → ℝ}
    (hm : Measurable (uncurry F))
    (hi : Integrable (fun p => uncurry F p ^ 2) (ν.prod volume)) :
    Integrable (fun s => (∫ z, F z s ∂μ)^2) ∧
    (∫ s, (∫ z, F z s ∂μ)^2) ≤ a^2 * ∫ p, uncurry F p ^ 2 ∂ν.prod volume := by
  let _ : IsFiniteMeasure μ := ⟨(hμ univ).trans_lt
    (show ENNReal.ofReal a * ν univ < ⊤ from ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩
  have he : ∀ᵐ s ∂(volume : Measure ℝ), (∫ z, F z s ∂μ)^2 ≤
      a^2 * ∫ z, F z s ^ 2 ∂ν :=
    hi.prod_left_ae.mono fun s hs => dominated_mean_square hν ha hμ hs
  have hj : Integrable (fun s => (∫ z, F z s ∂μ)^2) :=
    (hi.integral_prod_right.const_mul (a^2)).mono'
      (hm.stronglyMeasurable.integral_prod_left'.measurable.pow_const _).aestronglyMeasurable
      (he.mono fun s hs => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hs)
  refine ⟨hj,(integral_mono_ae hj (hi.integral_prod_right.const_mul (a^2)) he).trans_eq ?_⟩
  rw [integral_const_mul,integral_prod_symm _ hi]

end
end Flows.Framework

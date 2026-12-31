import Flows.Billiards3D.Fronts.FrontHolderRate

/-! # Signed measures carried by wave fronts -/

open MeasureTheory Set Function Filter Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Testing a difference of measures.
The two original measures may overlap after projection. -/
theorem signed_difference (μ ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : Y → ℝ} (hg : Measurable g) (hb : ∀ y, |g y| ≤ 1) :
    signedTest (μ.toSignedMeasure - ν.toSignedMeasure) g =
      (∫ y, g y ∂μ) - ∫ y, g y ∂ν := by
  let σ := μ.toSignedMeasure - ν.toSignedMeasure
  let J := σ.toJordanDecomposition
  have he : J.posPart + ν = μ + J.negPart := by
    apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add, ← sub_eq_sub_iff_add_eq_add]
    exact σ.toSignedMeasure_toJordanDecomposition
  have hi (m : Measure Y) [IsFiniteMeasure m] : Integrable g m :=
    (integrable_const 1).mono' hg.aestronglyMeasurable
      (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
  change (∫ y, g y ∂J.posPart) - (∫ y, g y ∂J.negPart) = _
  rw [sub_eq_sub_iff_add_eq_add, ← integral_add_measure (hi _) (hi _),
    ← integral_add_measure (hi _) (hi _), he]

/-- Positive contribution to the projected weight. -/
theorem positive_image {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ)
    {p : X → Y} (hp : Measurable p) :
    ∃ ν : Measure Y, IsFiniteMeasure ν ∧ ∀ g : Y → ℝ, Measurable g →
      (∫ y, g y ∂ν) = ∫ x, max (f x) 0 * g (p x) ∂μ := by
  let d := fun x => ENNReal.ofReal (max (f x) 0)
  have hm : AEMeasurable d μ := hf.pos_part.aemeasurable.ennreal_ofReal
  let : IsFiniteMeasure (μ.withDensity d) := by
    apply isFiniteMeasure_withDensity
    unfold d
    rw [← ofReal_integral_eq_lintegral_ofReal hf.pos_part
      (.of_forall fun x => le_max_right _ _)]
    exact ENNReal.ofReal_ne_top
  refine ⟨(μ.withDensity d).map p,inferInstance,fun g hg => ?_⟩
  rw [integral_map hp.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hm (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [d, ENNReal.toReal_ofReal (le_max_right _ _),smul_eq_mul]

/-- Signed pushforward of an integrable weight. -/
theorem signed_image {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ)
    {p : X → Y} (hp : Measurable p) :
    ∃ σ : SignedMeasure Y, ∀ g : Y → ℝ, Measurable g → (∀ y, |g y| ≤ 1) →
      signedTest σ g = ∫ x, f x * g (p x) ∂μ := by
  obtain ⟨a,ha,h₁⟩ := positive_image hf hp
  obtain ⟨b,hb,h₂⟩ := positive_image hf.neg hp
  refine ⟨a.toSignedMeasure - b.toSignedMeasure,fun g hg h => ?_⟩
  have hu : ∀ᵐ x ∂μ, ‖g (p x)‖ ≤ 1 :=
    .of_forall fun x => by rw [Real.norm_eq_abs]; exact h _
  have hm : AEStronglyMeasurable (fun x => g (p x)) μ := (hg.comp hp).aestronglyMeasurable (μ := μ)
  rw [signed_difference a b hg h,h₁ g hg,h₂ g hg,
    ← integral_sub (hf.pos_part.mul_bdd hm hu) (hf.neg.pos_part.mul_bdd hm hu)]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [Pi.neg_apply,← sub_mul]
  congr 1
  rcases le_total (f x) 0 with hx|hx
  · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx)]
    ring
  · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),sub_zero]

end Flows.Billiards3D.Front

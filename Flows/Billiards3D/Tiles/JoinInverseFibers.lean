import Flows.Billiards3D.Tiles.JoinFibers

/-! # A bound for the second marginal by reversing the integrals -/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {R : Set (X × X)}

/-- Upper bound by the reverse fiber mass.
The measure on the first projection need not be normalized. -/
theorem target_bound [IsFiniteMeasure μ] (hr : MeasurableSet R) {a C : ℝ≥0∞}
    (ha : 0 < a) (ha' : a ≠ ∞)
    (hl : ∀ᵐ x ∂μ, a ≤ μ (Prod.mk x ⁻¹' R))
    (hu : ∀ᵐ u ∂μ, μ ((fun x => (x,u)) ⁻¹' R) ≤ C*a)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, ∫⁻ u, g u ∂target μ R x ∂μ ≤ C * ∫⁻ u, g u ∂μ := by
  let f := R.indicator (g ∘ Prod.snd)
  have hf : Measurable f := (hg.comp measurable_snd).indicator hr
  calc
    _ ≤ ∫⁻ x, a⁻¹ * ∫⁻ u, f (x,u) ∂μ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hl] with x hx
      have he : (fun u => f (x,u)) = (Prod.mk x ⁻¹' R).indicator g := by
        ext u
        by_cases h : (x,u) ∈ R <;> simp [f, Set.indicator, Set.mem_preimage, h]
      rw [target,lintegral_smul_measure,he,lintegral_indicator (measurable_prodMk_left hr)]
      exact mul_le_mul_left (ENNReal.inv_le_inv.mpr hx) _
    _ = a⁻¹ * ∫⁻ u, ∫⁻ x, f (x,u) ∂μ ∂μ := by
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr ha.ne')]
      exact congrArg (a⁻¹ * ·) (lintegral_lintegral_swap hf.aemeasurable)
    _ ≤ a⁻¹ * ∫⁻ u, g u * (C*a) ∂μ := by
      apply mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [hu] with u hu'
      have he : (fun x => f (x,u)) =
          ((fun x => (x,u)) ⁻¹' R).indicator (fun _ => g u) := by
        ext x
        by_cases h : (x,u) ∈ R <;> simp [f, Set.indicator, Set.mem_preimage, h]
      rw [he, lintegral_indicator (measurable_prodMk_right hr), setLIntegral_const]
      exact mul_le_mul_right hu' _
    _ = _ := by
      rw [lintegral_mul_const _ hg,show a⁻¹ * ((∫⁻ u, g u ∂μ) * (C*a)) =
        (a⁻¹ * a) * (C * ∫⁻ u, g u ∂μ) by ac_rfl, ENNReal.inv_mul_cancel ha.ne' ha', one_mul]

end Flows.Billiards3D.Section

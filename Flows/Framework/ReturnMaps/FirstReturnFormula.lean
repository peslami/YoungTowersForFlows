module

public import Flows.Framework.Sections.SectionIntegral

/-! # The aligned first-return formula

Kac's identity introduces the reciprocal mass of the rectangle in
both the numerator and the denominator. Changing the origins leaves
both integrals unchanged.
-/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework.ReturnChart
open Tower Inducing
variable {X Y M ι S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace M]
    [MeasurableSpace S] {ψ : BorelFlow M} {P : SectionMap ψ S}
    (D : ReturnChart P X Y ι) (H : Alignment D.rectangle)
    {μ : Measure S} [IsFiniteMeasure μ] {g : M → ℝ} {L : ℝ}

/-- Section numerator. Integrate the orbit from the
original section point up to the next visit to the rectangle. -/
theorem numerator (h : FirstReturn P.f (range D.point) D.steps μ)
    (ht : Integrable P.τ μ) (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) :
    (∫ p, ψ.segment g (D.rectangle.point p) (D.rectangle.t p) ∂D.normalized μ) =
      ((μ (range D.point))⁻¹).toReal * ∫ x, ψ.segment g (P.embed x) (P.τ x) ∂μ := by
  have hm := (ψ.measurable_segment hg).comp (P.embedding.prodMk P.roof_measurable)
  have hi := ψ.integrable_segment hg hb P.embedding ht
  refine Eq.trans (integral_congr_ae ?_) (D.normalized_kac h hm hi)
  exact Eventually.of_forall fun p => P.segment_sum hg hb (D.n p.1) (D.point p)

omit [IsFiniteMeasure μ] in
/-- Strip coverage in the chart. Transfer the
almost-everywhere departure condition to the normalized restriction. -/
theorem normalized_cover [Countable ι] (ha : ∀ i, MeasurableSet (D.strip i))
    (hs : ∀ᵐ x ∂μ.restrict (range D.point),
    ∃ i, (D.coords x).1 ∈ D.strip i) :
    ∀ᵐ p ∂D.normalized μ, ∃ i, p.1 ∈ D.strip i := by
  apply Measure.smul_absolutelyContinuous.ae_le
  exact (ae_map_iff D.inverse.aemeasurable
    (by simp only [ofPred_exists]; exact MeasurableSet.iUnion (fun i => measurable_fst (ha i)))).mpr hs

/-- Lemma 2.8 (First-return formula). The two signed integrals use
the normalized restriction in rectangle coordinates. The original
section roof is nonnegative and integrable. -/
theorem aligned_formula (hp : μ (range D.point) ≠ 0)
    (h : FirstReturn P.f (range D.point) D.steps μ)
    (hs : ∀ᵐ p ∂D.normalized μ, ∃ i, p.1 ∈ D.strip i)
    (ht : Integrable P.τ μ) (hτ : ∀ᵐ x ∂μ, 0 ≤ P.τ x)
    (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) :
    (∫ p, g p ∂P.phase μ) =
      (∫ p, H.timeS p.1 ∂D.normalized μ)⁻¹ *
      ∫ p, ψ.segment g (H.stable p) (H.timeS p.1) ∂D.normalized μ := by
  let _ : IsFiniteMeasure (D.normalized μ) :=
    ⟨by rw [D.normalized_mass hp]; exact ENNReal.one_lt_top⟩
  have hi := D.integrable_time hp h ht
  have hm := D.normalized_invariant h
  have hn : (∫ p, D.rectangle.t p ∂D.normalized μ) =
      ((μ (range D.point))⁻¹).toReal * ∫ x, P.τ x ∂μ :=
    D.normalized_kac h P.roof_measurable ht
  have he : ((μ (range D.point))⁻¹).toReal ≠ 0 :=
    (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr hp)).ne'
  rw [P.phase_integral ht hτ hg hb,H.stable_mean hm hs hi,H.stable_integral hm hs hi hg hb,
    D.numerator h ht hg hb,hn,mul_inv_rev,mul_assoc,inv_mul_cancel_left₀ he]

end Flows.Framework.ReturnChart

module

public import ErgodicTheory.Inducing.Coverage
public import Flows.Framework.ReturnMaps.FirstReturnFormula

/-! # First-return hypotheses in the original chart

For an invertible measure-preserving section, meeting the rectangle
somewhere on the two-sided orbit suffices. Restricting to the
rectangle then transfers the specified strip lengths to the return
time in section coordinates.
-/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework

namespace ReturnChart
open Inducing
variable {X Y M ι S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace M]
    [MeasurableSpace S] {ψ : BorelFlow M} {P : SectionMap ψ S}
    (D : ReturnChart P X Y ι) (H : Alignment D.rectangle) {μ : Measure S}

/-- Chart criterion. A first return on the covered
strips supplies the first-return condition almost everywhere on the
rectangle. -/
theorem first_return (hf : MeasurePreserving P.f μ μ) (hr : MeasurableSet (range D.point))
    (hit : ∀ᵐ x ∂μ, ∃ j : ℕ, P.f^[j] x ∈ range D.point)
    (hs : ∀ᵐ x ∂μ.restrict (range D.point), ∃ i, (D.coords x).1 ∈ D.strip i)
    (h : ∀ i x, x ∈ D.strip i → ∀ y, IsLeast
      {j : ℕ | 0 < j ∧ P.f^[j] (D.point (x,y)) ∈ range D.point} (D.length i)) :
    FirstReturn P.f (range D.point) D.steps μ := by
  refine ⟨hf,hr,D.index.comp (measurable_fst.comp D.inverse),hit,?_⟩
  filter_upwards [ae_restrict_mem hr,hs] with z hz hi
  obtain ⟨i,hi⟩ := hi
  have hw := h i _ hi (D.coords z).2
  rw [Prod.mk.eta,D.point_coords hz] at hw
  rwa [steps,D.constant i _ hi]

/-- Future marginal. The stable roof depends only
on the future, so its mean can be computed against that marginal. -/
theorem mean_fst (μ : Measure S) :
    (∫ x, H.timeS x ∂(D.normalized μ).fst) = ∫ p, H.timeS p.1 ∂D.normalized μ :=
  integral_map measurable_fst.aemeasurable H.clocks.1.aestronglyMeasurable

variable [IsFiniteMeasure μ]

/-- Mean return time. The mean stable time is the
original mean roof divided by the mass of the rectangle. -/
theorem mean_return (hp : μ (range D.point) ≠ 0)
    (h : FirstReturn P.f (range D.point) D.steps μ)
    (hs : ∀ᵐ p ∂D.normalized μ, ∃ i, p.1 ∈ D.strip i)
    (ht : Integrable P.τ μ) :
    (∫ x, H.timeS x ∂(D.normalized μ).fst) =
      ((μ (range D.point))⁻¹).toReal * ∫ x, P.τ x ∂μ := by
  let _ : IsFiniteMeasure (D.normalized μ) :=
    ⟨by rw [D.normalized_mass hp]; exact ENNReal.one_lt_top⟩
  rw [D.mean_fst H,H.stable_mean (D.normalized_invariant h) hs (D.integrable_time hp h ht)]
  exact D.normalized_kac h P.roof_measurable ht

/-- Rectangle measure. Apply the first-return
formula to the specified strips and use the future marginal. -/
theorem rectangle_measure [Countable ι] (ha : ∀ i, MeasurableSet (D.strip i))
    (hf : MeasurePreserving P.f μ μ) (hr : MeasurableSet (range D.point))
    (hp : μ (range D.point) ≠ 0)
    (hit : ∀ᵐ x ∂μ, ∃ j : ℕ, P.f^[j] x ∈ range D.point)
    (hs : ∀ᵐ x ∂μ.restrict (range D.point), ∃ i, (D.coords x).1 ∈ D.strip i)
    (h : ∀ i x, x ∈ D.strip i → ∀ y, IsLeast
      {j : ℕ | 0 < j ∧ P.f^[j] (D.point (x,y)) ∈ range D.point} (D.length i))
    (ht : Integrable P.τ μ) (hτ : ∀ᵐ x ∂μ, 0 ≤ P.τ x)
    {g : M → ℝ} {L : ℝ} (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) :
    (∫ p, g p ∂P.phase μ) =
      (∫ x, H.timeS x ∂(D.normalized μ).fst)⁻¹ *
      ∫ p, ψ.segment g (H.stable p) (H.timeS p.1) ∂D.normalized μ := by
  rw [D.mean_fst H]
  exact D.aligned_formula H hp (D.first_return hf hr hit hs h) (D.normalized_cover ha hs)
    ht hτ hg hb

/-- Positive roof normalization. For a positive
original roof the projected measure has mass one and the mean
stable return time is positive, even for signed stable times. -/
theorem normalization (hp : μ (range D.point) ≠ 0)
    (h : FirstReturn P.f (range D.point) D.steps μ)
    (hs : ∀ᵐ p ∂D.normalized μ, ∃ i, p.1 ∈ D.strip i)
    (ht : Integrable P.τ μ) (hτ : ∀ᵐ x ∂μ, 0 < P.τ x) :
    P.phase μ univ = 1 ∧ 0 < ∫ x, H.timeS x ∂(D.normalized μ).fst := by
  have hn : ∀ᵐ x ∂μ, 0 ≤ P.τ x := hτ.mono fun _ hx => hx.le
  have hm : 0 < ∫ x, P.τ x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae hn ht]
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hp) (measure_mono_ae
      (hτ.mono fun _ hx _ => hx.ne'))
  constructor
  · rw [integral_eq_lintegral_of_nonneg_ae hn P.roof_measurable.aestronglyMeasurable] at hm
    rw [SectionMap.phase,Measure.map_apply P.project_measurable MeasurableSet.univ,preimage_univ]
    exact Tower.lift_mass μ P.roof_measurable (ENNReal.toReal_pos_iff.mp hm).1.ne'
      (ENNReal.toReal_pos_iff.mp hm).2.ne
  · rw [D.mean_return H hp h hs ht]
    exact mul_pos (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr hp)) hm

end ReturnChart
end Flows.Framework

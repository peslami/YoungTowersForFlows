module

public import Flows.Framework.Recovery.MeanPrimitive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # Weighted derivative bounds for plaque averages -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}
open Function
open scoped Topology
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℝ → ℝ}

/-- Changing representatives.
The weight is fixed when replacing a profile on a null set. -/
theorem WeightedHeight.congr (hf : WeightedHeight f a d K) (he : f =ᵐ[volume] g) :
    WeightedHeight g a d K := by
  unfold WeightedHeight at *
  apply hf.translated (a := 0)
  filter_upwards [he] with s hs
  rw [sub_zero,hs]

namespace SobolevLine

/-- Sobolev norm from weighted bounds.
Drop the exponential weight before summing the squared norms. -/
theorem norm_of_weight (h : SobolevLine f) (ha : 0 ≤ a) (hm : Measurable f)
    (hf : WeightedHeight f a d K) (hg : WeightedHeight (deriv h.value) a d K) :
    h.normH1 ≤ 2*K := by
  have hu := (hf.ordinary ha hm).size
  have hv := (hg.ordinary ha (measurable_deriv _)).size
  rw [heightSize_eq h.finite] at hu
  rw [heightSize_eq h.gradient] at hv
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) hf.1,?_⟩
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu 2,pow_le_pow_left₀ (norm_nonneg _) hv 2]

/-- Sobolev mean at a common displacement.
Integrate the measurable slope representatives. The mean agrees
almost everywhere with a primitive of their integral, so its
derivative inherits the full weighted bound. -/
theorem mean (hμ : μ univ = 1) (ha : 0 < a) (hm : Measurable (uncurry F))
    (hf : ∀ z, WeightedHeight (F z) a d K) (h : ∀ z, SobolevLine (F z))
    (hg : ∀ z, WeightedHeight (deriv (h z).value) a d K) :
    ∃ w : SobolevLine (fun s => ∫ z, F z s ∂μ), WeightedHeight (deriv w.value) a d K := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  let D := fun z => slopeVersion (h z).value
  have hd : Measurable (uncurry D) := measurable_slope (measurable_value hm h)
  have he (z) : WeightedHeight (D z) a d K := (hg z).congr (h z).slope_agrees.symm
  obtain ⟨_,_,hc⟩ := WeightedHeight.family ha
  have hi := (hc hμ F (fun _ => d) K hm (Eventually.of_forall hf)).1
  have hj := (hc hμ D (fun _ => d) K hd (Eventually.of_forall he)).1
  obtain ⟨b,c,hw⟩ := mean_primitive hm hi h hj (fun z => (h z).slope_agrees)
  let G := fun s => ∫ z, D z s ∂μ
  let u := fun s => c + ∫ v in b..s, G v
  have hG : Integrable G := hj.integral_prod_right
  have hu : G =ᵐ[volume] deriv u :=
    (LocallyIntegrable.ae_hasDerivAt_integral hG.locallyIntegrable).mono fun s hs =>
      ((hs b).const_add c).deriv.symm
  have hb : WeightedHeight (deriv u) a d K := (WeightedHeight.mean hμ hd he).congr hu
  have hv : Measurable (fun s => ∫ z, F z s ∂μ) :=
    hm.stronglyMeasurable.integral_prod_left'.measurable
  exact ⟨⟨u,hw,primitive_ac hG b c,
    (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr
      ((WeightedHeight.mean hμ hm hf).ordinary ha.le hv).2.1,
    (memLp_two_iff_integrable_sq (measurable_deriv u).aestronglyMeasurable).mpr
      (hb.ordinary ha.le (measurable_deriv u)).2.1⟩,hb⟩

end SobolevLine
end
end Flows.Framework

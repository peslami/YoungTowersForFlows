module

public import Flows.Framework.Recovery.SobolevMean

/-! # Translation and subtraction of Sobolev profiles -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}
open Function
open scoped Topology
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℝ → ℝ}
namespace SobolevLine

/-- Absolute continuity after translation.
Use the translated derivative as integrand with the left argument
of the interval as base point. -/
theorem translate_ac (h : SobolevLine f) (v u w : ℝ) :
    AbsolutelyContinuousOnInterval (fun s => h.value (s+v)) u w := by
  have hi : IntervalIntegrable (fun s => deriv h.value (s+v)) volume u w :=
    intervalIntegrable_iff.mpr ((((h.gradient.comp_measurePreserving (measurePreserving_add_right volume v)).locallyIntegrable
      (by norm_num)).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have he : (fun s => h.value (s+v)) = (fun _ => h.value (u+v)) +
      (fun s => ∫ x in u..s, deriv h.value (x+v)) := by
    funext s
    rw [Pi.add_apply,intervalIntegral.integral_comp_add_right,
      (h.local_ac (u+v) (s+v)).integral_deriv_eq_sub,add_sub_cancel]
  rw [he]
  exact (contDiff_const.contDiffOn.absolutelyContinuousOnInterval).add
    (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)

/-- Translated derivative bound.
Apply the same translation to the continuous representative and
to its almost-everywhere derivative. -/
theorem translated_weight (h : SobolevLine f) (hg : WeightedHeight (deriv h.value) a d K)
    (v : ℝ) : ∃ k : SobolevLine (fun s => f (s+v)), WeightedHeight (deriv k.value) a (v+d) K := by
  have hp := measurePreserving_add_right (volume : Measure ℝ) v
  have he : deriv (fun s => h.value (s+v)) = fun s => deriv h.value (s+v) :=
    funext (deriv_comp_add_const h.value v)
  refine ⟨⟨fun s => h.value (s+v),hp.quasiMeasurePreserving.ae_eq_comp h.agrees,
    h.translate_ac v,h.finite.comp_measurePreserving hp,?_⟩,?_⟩
  · rw [he]
    exact h.gradient.comp_measurePreserving hp
  change WeightedHeight (deriv (fun s => h.value (s+v))) _ _ _
  rw [he]
  exact hg.translate v

/-- Derivative of a difference.
Restrict to the common full set of differentiability of the
two representatives before applying the subtraction rule. -/
theorem difference_weight (h : SobolevLine f) (k : SobolevLine g)
    (hf : WeightedHeight (deriv h.value) a d K) (hg : WeightedHeight (deriv k.value) a d K) :
    ∃ w : SobolevLine (fun s => f s - g s), WeightedHeight (deriv w.value) a d (2*K) := by
  have he : (fun s => deriv h.value s - deriv k.value s) =ᵐ[volume] deriv (h.value - k.value) := by
    filter_upwards [h.differentiable_ae,k.differentiable_ae] with s hs ht
    exact (deriv_sub hs ht).symm
  exact ⟨⟨h.value - k.value,h.agrees.sub k.agrees,fun u v =>
    (h.local_ac u v).sub (k.local_ac u v),h.finite.sub k.finite,
    (h.gradient.sub k.gradient).ae_eq he⟩,
    (hf.difference hg ((measurable_deriv _).sub (measurable_deriv _))).congr he⟩

end SobolevLine
end
end Flows.Framework

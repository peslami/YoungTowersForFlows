module

public import ErgodicTheory.NaturalExtension.Words
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Change of variables on the return strips

We sum the strip identities before using invariance. Overlaps of zero
measure are allowed. Throughout, the branch weights are functions of the
future after the return.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Flows.Framework

variable {ι X Y : Type*} [MeasurableSpace X]

/-- Integral data of the strips. The map \`F\` is a
measurable representative of the return map on the covered set. -/
structure StripLaw (B : BranchData X Y ι) (q : ι → X → ℝ)
    (F : X → X) (A : ι → Set X) (ν : Measure X) : Prop where
  sets : ∀ i, MeasurableSet (A i)
  cover : ∀ᵐ x ∂ν, x ∈ ⋃ i, A i
  disjoint : Pairwise (Function.onFun (AEDisjoint ν) A)
  inverse : ∀ i, Measurable (B.inverse i)
  inside : ∀ i x, B.inverse i x ∈ A i
  right : ∀ i x, F (B.inverse i x) = x
  left : ∀ i x, x ∈ A i → B.inverse i (F x) = x
  invariant : MeasurePreserving F ν ν
  positive : ∀ i x, 0 < q i x
  measurable : ∀ i, Measurable (q i)
  change : ∀ i (f : X → ℝ≥0∞), Measurable f →
    (∫⁻ x in A i, f x ∂ν) = ∫⁻ x, ENNReal.ofReal (q i x) * f (B.inverse i x) ∂ν

variable {B : BranchData X Y ι} {q : ι → X → ℝ} {F : X → X}
  {A : ι → Set X} {ν : Measure X} [Countable ι]

/-- Summing the strip integrals. This is the identity
used for invariance of the inverse map of the extension. -/
theorem StripLaw.sum_integral (h : StripLaw B q F A ν)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ∑' i, ENNReal.ofReal (q i x) * f (B.inverse i x) ∂ν) = ∫⁻ x, f x ∂ν := by
  have he : (⋃ i, A i) =ᵐ[ν] (univ : Set X) :=
    h.cover.mono fun _ hx => ⟨fun _ => trivial, fun _ => hx⟩
  rw [lintegral_tsum (f := fun i x => ENNReal.ofReal (q i x) * f (B.inverse i x)) (fun i => ((h.measurable i).ennreal_ofReal.mul
    (hf.comp (h.inverse i))).aemeasurable)]
  simp_rw [← h.change _ f hf]
  rw [← lintegral_iUnion₀ (fun i => (h.sets i).nullMeasurableSet) h.disjoint f,
    Measure.restrict_congr_set he, Measure.restrict_univ]

/-- Normalization almost everywhere. Invariance applied
to each set gives the integral of the sum of the weights. -/
theorem StripLaw.total_ae [IsFiniteMeasure ν] (h : StripLaw B q F A ν) :
    ∀ᵐ x ∂ν, ∑' i, ENNReal.ofReal (q i x) = 1 := by
  have hm : Measurable fun x => ∑' i, ENNReal.ofReal (q i x) :=
    Measurable.tsum fun i => (h.measurable i).ennreal_ofReal
  change (fun x => ∑' i, ENNReal.ofReal (q i x)) =ᵐ[ν] fun _ => 1
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm measurable_const
  intro S hS _
  let f := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hS
  have hh := h.sum_integral (f ∘ F) (hf.comp h.invariant.measurable)
  simp only [Function.comp_apply, h.right] at hh
  rw [h.invariant.lintegral_comp hf] at hh
  simp_rw [ENNReal.tsum_mul_right] at hh
  rw [← lintegral_indicator hS, ← lintegral_indicator hS]
  simpa [f, mul_ite, Set.indicator] using hh

end Flows.Framework

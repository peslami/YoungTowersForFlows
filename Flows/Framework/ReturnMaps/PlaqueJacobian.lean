module

public import Flows.Framework.ReturnMaps.FutureSection

/-! # Unstable Jacobians and stable holonomy

Use the same future coordinate on all unstable plaques. The
measure on the image plaque is expressed relative to the
reference plaque after projection along stable plaques.
-/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*} [MeasurableSpace X] {B : BranchData X Y ι}
    {F : X → X} {A : ι → Set X} {μ : Measure X} {q : ι → X → ℝ}
variable {ν : ι → Measure X} {J H : ι → X → ℝ}

/-- Plaque change of variables. The forward
logarithmic Jacobian J is evaluated at departure. The logarithmic
density H of the projected image plaque is evaluated at arrival.
The plaque measures use the same normalization factor. -/
structure PlaqueJacobian (B : BranchData X Y ι) (F : X → X) (A : ι → Set X)
    (μ : Measure X) (ν : ι → Measure X) (J H : ι → X → ℝ) : Prop where
  mass : μ univ = 1
  sets : ∀ i, MeasurableSet (A i)
  cover : ∀ᵐ x ∂μ, x ∈ ⋃ i, A i
  disjoint : Pairwise (onFun (AEDisjoint μ) A)
  inverse : ∀ i, Measurable (B.inverse i)
  inside : ∀ i x, B.inverse i x ∈ A i
  right : ∀ i x, F (B.inverse i x) = x
  left : ∀ i x, x ∈ A i → B.inverse i (F x) = x
  future : Measurable F
  jacobian : ∀ i, Measurable (J i)
  density : ∀ i, Measurable (H i)
  forward : ∀ i (f : X → ℝ≥0∞), Measurable f →
    (∫⁻ z in A i, ENNReal.ofReal (Real.exp (J i z)) * f (F z) ∂μ) = ∫⁻ x, f x ∂ν i
  holonomy : ∀ i, ν i = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (H i x)))

namespace PlaqueJacobian

/-- Inverse quotient weight. Pull the forward
Jacobian back by the inverse branch before taking its reciprocal. -/
noncomputable def weight (B : BranchData X Y ι) (J H : ι → X → ℝ) (i : ι) (x : X) :=
  Real.exp (H i x - J i (B.inverse i x))

variable (g : PlaqueJacobian B F A μ ν J H)
include g

/-- Inverse change of variables. The forward
Jacobian cancels exactly on the departure strip. -/
theorem change (i : ι) (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in A i, f z ∂μ) =
      ∫⁻ x, ENNReal.ofReal (weight B J H i x) * f (B.inverse i x) ∂μ := by
  let t (x : X) := ENNReal.ofReal (Real.exp (-J i (B.inverse i x))) * f (B.inverse i x)
  have ht : Measurable t :=
    (g.jacobian i |>.comp (g.inverse i)).neg.exp.ennreal_ofReal.mul (hf.comp (g.inverse i))
  have he := g.forward i t ht
  rw [g.holonomy,lintegral_withDensity_eq_lintegral_mul _ (g.density i).exp.ennreal_ofReal ht] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (g.sets i)] with z hz
    simp only [t,g.left i z hz,← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add,add_neg_cancel,Real.exp_zero,ENNReal.ofReal_one,one_mul]
  · apply lintegral_congr
    intro x
    rw [weight,sub_eq_add_neg,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc]
    rfl

/-- Reference law from plaque measures. This
uses the two geometric changes of variables before normalization
by an invariant density. -/
theorem reference : ReferenceLaw B (weight B J H) F A μ :=
  ⟨g.mass,g.sets,g.cover,g.disjoint,g.inverse,g.inside,g.right,g.left,g.future,
    fun i => ((g.density i).sub ((g.jacobian i).comp (g.inverse i))).exp,g.change⟩

end PlaqueJacobian
end Flows.Framework

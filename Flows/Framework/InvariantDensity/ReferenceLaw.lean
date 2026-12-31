module

public import Flows.Framework.Towers.YoungStructure
public import Flows.Framework.Towers.CountAgreement

/-! # Reference measures before normalization

The strip change of variables is available before the future
measure is invariant. In particular the sum defining the transfer
operator preserves integrals against this reference measure.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
open Topology
variable [MeasurableSpace X] {B : BranchData X Y ι} {q : ι → X → ℝ}
    {F : X → X} {A : ι → Set X} {μ : Measure X}

/-- Reference strip law. The reference measure
has mass one. No invariance condition is imposed on the future map. -/
structure ReferenceLaw (B : BranchData X Y ι) (q : ι → X → ℝ)
    (F : X → X) (A : ι → Set X) (μ : Measure X) : Prop where
  mass : μ univ = 1
  sets : ∀ i, MeasurableSet (A i)
  cover : ∀ᵐ x ∂μ, x ∈ ⋃ i, A i
  disjoint : Pairwise (onFun (AEDisjoint μ) A)
  inverse : ∀ i, Measurable (B.inverse i)
  inside : ∀ i x, B.inverse i x ∈ A i
  right : ∀ i x, F (B.inverse i x) = x
  left : ∀ i x, x ∈ A i → B.inverse i (F x) = x
  future : Measurable F
  measurable : ∀ i, Measurable (q i)
  change : ∀ i (f : X → ℝ≥0∞), Measurable f →
    (∫⁻ x in A i, f x ∂μ) = ∫⁻ x, ENNReal.ofReal (q i x) * f (B.inverse i x) ∂μ

/-- Transfer operator. The branch weights are
evaluated at the arrival coordinate. -/
noncomputable def transfer (B : BranchData X Y ι) (q : ι → X → ℝ)
    (f : X → ℝ) (x : X) : ℝ := ∑' i, q i x * f (B.inverse i x)

namespace ReferenceLaw
variable (g : ReferenceLaw B q F A μ)
include g

/-- Mass of a strip. Test the branch identity
against the constant function one. -/
theorem strip_mass (i : ι) : (∫⁻ x, ENNReal.ofReal (q i x) ∂μ) = μ (A i) := by
  simpa using (g.change i (fun _ => 1) measurable_const).symm

variable [Countable ι]

/-- Summable strip masses. The overlaps are null,
so summing the masses gives the mass of the covered set. -/
theorem summable_mass : Summable (fun i => μ.real (A i)) := by
  apply ENNReal.summable_toReal
  rw [← measure_iUnion₀ g.disjoint (fun i => (g.sets i).nullMeasurableSet)]
  exact ne_top_of_le_ne_top (g.mass.trans_ne ENNReal.one_ne_top) (measure_mono (subset_univ _))

/-- Integral identity. The sum over the strips
covers almost every future exactly once. -/
theorem sum_integral (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ∑' i, ENNReal.ofReal (q i x) * f (B.inverse i x) ∂μ) = ∫⁻ x, f x ∂μ := by
  have he : (⋃ i, A i) =ᵐ[μ] (univ : Set X) :=
    g.cover.mono fun _ hx => ⟨fun _ => trivial, fun _ => hx⟩
  rw [lintegral_tsum (f := fun i x => ENNReal.ofReal (q i x) * f (B.inverse i x))
    (fun i => ((g.measurable i).ennreal_ofReal.mul (hf.comp (g.inverse i))).aemeasurable)]
  simp_rw [← g.change _ f hf]
  rw [← lintegral_iUnion₀ (fun i => (g.sets i).nullMeasurableSet) g.disjoint f,
    Measure.restrict_congr_set he,Measure.restrict_univ]

/-- Measurable transfer. Each branch contribution
is measurable. -/
theorem measurable_transfer {f : X → ℝ} (hf : Measurable f) :
    Measurable (transfer B q f) :=
  Measurable.tsum fun i => (g.measurable i).mul (hf.comp (g.inverse i))

end ReferenceLaw
end Flows.Framework

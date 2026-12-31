module

public import Flows.Framework.ReturnMaps.FutureMetric
public import Flows.Framework.InvariantDensity.ReferenceLaw

/-! # The quotient change of variables and full support

The quotient Jacobian is used in integral form. Its positivity
propagates a null set through each inverse branch. Applying this
to a cylinder would make the entire future space null.
-/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
open Tower Past
variable {S X ι M : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S}
namespace MapSection
variable {D : MapSection P X ι} {C α : ℝ}
open scoped ENNReal
variable [Countable ι] [MeasurableSingletonClass ι] {μ : Measure X} {q : ι → X → ℝ}

/-- Quotient weights. These are the integral
data required from the unstable plaque before normalization. -/
structure QuotientLaw (D : MapSection P X ι) (μ : Measure X) (q : ι → X → ℝ) : Prop where
  mass : μ univ = 1
  positive : ∀ i x, 0 < q i x
  measurable : ∀ i, Measurable (q i)
  change : ∀ i (f : X → ℝ≥0∞), Measurable f →
    (∫⁻ x in {x | D.label x = i}, f x ∂μ) =
      ∫⁻ x, ENNReal.ofReal (q i x) * f (D.pre i x) ∂μ

/-- Symbolic branch data. The inverse future
maps come from the quotient and the stable maps prepend one label. -/
noncomputable def branches (H : Alignment D.rectangle) : BranchData X (ℕ → ι) ι :=
  ⟨H.shift,D.pre,prepend,H.timeS,H.timeU⟩

namespace QuotientLaw
variable [StandardBorelSpace X] (g : QuotientLaw D μ q) (hi : Injective D.labels)
include g hi

/-- Reference law. Fibers of the departure label
are disjoint and cover the entire space of infinite futures. -/
theorem reference (H : Alignment D.rectangle) :
    ReferenceLaw (branches H) q D.F D.rectangle.strip μ where
  mass := g.mass
  sets i := D.symbol (measurableSet_singleton i)
  cover := Eventually.of_forall fun x => mem_iUnion.mpr ⟨D.label x,rfl⟩
  disjoint := by
    intro i j hij
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact Eventually.of_forall fun x hx =>
      hij ((show D.label x = i from hx.1).symm.trans hx.2)
  inverse := measurable_pre hi
  inside := D.inside
  right := D.right
  left i x hx := by
    change D.label x = i at hx
    subst i
    exact pre_left hi x
  future := D.future
  measurable := g.measurable
  change := g.change

/-- Preimage of a null set. A positive weight
cannot annihilate a set of positive measure. -/
theorem null_pre (i : ι) {s : Set X} (hs : MeasurableSet s) (hn : μ s = 0) :
    μ (D.pre i ⁻¹' s) = 0 := by
  let f := s.indicator fun _ => (1 : ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hs
  have he := (g.change i f hf).symm
  have hz : (μ.restrict {x | D.label x = i}) s = 0 :=
    le_antisymm ((Measure.restrict_le_self (μ := μ) s).trans hn.le) bot_le
  rw [show (∫⁻ x in {x | D.label x = i}, f x ∂μ) = 0 by
    simp [f,lintegral_indicator hs,hz]] at he
  have hm : Measurable (fun x => ENNReal.ofReal (q i x) * f (D.pre i x)) :=
    (g.measurable i).ennreal_ofReal.mul (hf.comp (measurable_pre hi i))
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [(lintegral_eq_zero_iff hm).mp he] with x hx
  intro h
  have h1 : f (D.pre i x) = 1 := indicator_of_mem (show D.pre i x ∈ s from h) _
  exact (ENNReal.ofReal_pos.mpr (g.positive i x)).ne' (by simpa [h1] using hx)

end QuotientLaw
end MapSection
end Flows.Framework

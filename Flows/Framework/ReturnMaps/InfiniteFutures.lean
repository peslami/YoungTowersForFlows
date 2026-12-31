module

public import Flows.Framework.InvariantDensity.ReferenceLaw

/-! # Futures with a return at every stage

The section map can be extended measurably off the strips.
Membership in the domain tests each departure, starting at zero.
-/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*} [MeasurableSpace X] {B : BranchData X Y ι}
    {F : X → X} {A : ι → Set X} {μ : Measure X} {q : ι → X → ℝ}

/-- Domain of infinite returns. At each
iterate the future lies in at least one strip. -/
def futures (F : X → X) (A : ι → Set X) : Set X :=
  {x | ∀ n : ℕ, F^[n] x ∈ ⋃ i, A i}

namespace ReferenceLaw
variable [Countable ι] (g : ReferenceLaw B q F A μ)
include g

/-- Borel domain. Every finite departure test is
measurable for the original measurable structure. -/
theorem measurable_futures : MeasurableSet (futures F A) := by
  unfold futures
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun n => (g.future.iterate n) (MeasurableSet.iUnion g.sets)

/-- Pullback of a null set. The integral on each
strip reduces to an integral supported on the given null set. -/
theorem pull_null {s : Set X} (hs : MeasurableSet s) (hz : μ s = 0) :
    μ (F ⁻¹' s) = 0 := by
  have h (i : ι) : μ.restrict (A i) (F ⁻¹' s) = 0 := by
    let f := (F ⁻¹' s).indicator fun _ => (1 : ℝ≥0∞)
    have hf : Measurable f := measurable_const.indicator (g.future hs)
    have he := g.change i f hf
    have ht : (∫⁻ x, ENNReal.ofReal (q i x) * f (B.inverse i x) ∂μ) = 0 := by
      refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx
      simp [f,g.right,hx]
    simpa [f,lintegral_indicator (g.future hs)] using he.trans ht
  have ha : ∀ᵐ x ∂μ, ∀ i, x ∈ A i → x ∉ F ⁻¹' s :=
    ae_all_iff.mpr fun i => (ae_restrict_iff' (g.sets i)).mp
      (measure_eq_zero_iff_ae_notMem.mp (h i))
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [g.cover,ha] with x hx ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact ht i hi

/-- Full measure. The omitted points fail one
of countably many departure tests. -/
theorem full_futures : ∀ᵐ x ∂μ, x ∈ futures F A := by
  change ∀ᵐ x ∂μ, ∀ n : ℕ, F^[n] x ∈ ⋃ i, A i
  apply ae_all_iff.mpr
  intro n
  induction n with
  | zero => exact g.cover
  | succ n ih =>
    simp only [iterate_succ_apply]
    exact ae_iff.mpr (g.pull_null ((g.future.iterate n) (MeasurableSet.iUnion g.sets)).compl
      (ae_iff.mp ih))

/-- Inclusion of the retained futures. The
reference measure is recovered without rescaling. -/
theorem inclusion_futures :
    MeasurePreserving (Subtype.val : futures F A → X) (μ.comap Subtype.val) μ := by
  refine ⟨measurable_subtype_coe,?_⟩
  rw [(MeasurableEmbedding.subtype_coe g.measurable_futures).map_comap,
    Subtype.range_coe,Measure.restrict_eq_self_of_ae_mem g.full_futures]

end ReferenceLaw
end Flows.Framework

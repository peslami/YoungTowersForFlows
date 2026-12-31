module

public import Flows.Framework.ReturnMaps.FutureRestriction

/-! # Change of variables on the restricted domain -/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*} [MeasurableSpace X] {B : BranchData X Y ι}
    {F : X → X} {A : ι → Set X} {μ : Measure X} {q : ι → X → ℝ}

namespace ReferenceLaw
variable [Countable ι] (g : ReferenceLaw B q F A μ)
include g

/-- Restricted mass. The omitted futures have
measure zero. -/
theorem future_mass : μ.comap (Subtype.val : futures F A → X) univ = 1 := by
  simpa [g.mass] using g.inclusion_futures.measure_preimage (MeasurableSet.univ.nullMeasurableSet)

/-- Restricted strip identity. Extend the test
function measurably and use the original strip identity. The
inverse image of a retained future is again retained. -/
theorem future_change (i : ι) (f : futures F A → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in Subtype.val ⁻¹' A i, f x ∂μ.comap Subtype.val) =
      ∫⁻ x, ENNReal.ofReal (q i x.val) * f (g.preFuture i x) ∂μ.comap Subtype.val := by
  let u : futures F A → X := Subtype.val
  let t := Function.extend u f (fun _ => 0)
  have ht : Measurable t :=
    (MeasurableEmbedding.subtype_coe g.measurable_futures).measurable_extend hf measurable_const
  have he (x) : t (u x) = f x := Subtype.val_injective.extend_apply _ _ _
  have hw : Measurable (fun z => ENNReal.ofReal (q i z) * t (B.inverse i z)) :=
    (g.measurable i).ennreal_ofReal.mul (ht.comp (g.inverse i))
  calc
    _ = ∫⁻ x in u ⁻¹' A i, t (u x) ∂μ.comap u := by simp only [he]; rfl
    _ = ∫⁻ z in A i, t z ∂μ :=
      (g.inclusion_futures.restrict_preimage (g.sets i)).lintegral_comp ht
    _ = ∫⁻ z, ENNReal.ofReal (q i z) * t (B.inverse i z) ∂μ := g.change i t ht
    _ = ∫⁻ x, ENNReal.ofReal (q i x.val) * t (u (g.preFuture i x)) ∂μ.comap u :=
      (g.inclusion_futures.lintegral_comp hw).symm
    _ = _ := by simp only [he]; rfl

/-- Integrability under restriction. The same
argument applies to the section length and its exponential. -/
theorem future_integrable {r : X → ℝ} (hr : Integrable r μ) :
    Integrable (fun x : futures F A => r x.val) (μ.comap Subtype.val) :=
  g.inclusion_futures.integrable_comp_of_integrable hr

/-- Other unstable plaques. Absolute continuity
in the same future coordinate transfers the full measure assertion
without requiring a new strip Jacobian on each plaque. -/
theorem full_plaque {ν : Measure X} (hν : ν ≪ μ) :
    ∀ᵐ x ∂ν, x ∈ futures F A :=
  ae_iff.mpr (hν (ae_iff.mp g.full_futures))

end ReferenceLaw
end Flows.Framework

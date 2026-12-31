module

public import ErgodicTheory.Inducing.InducedMeasure

/-! # From two-sided orbit coverage to a future visit -/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework

/-- Two-sided coverage. The set of points with
a future hit is invariant up to null sets. Thus it includes almost
every point with a past hit. -/
theorem Inducing.forward_hit {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsFiniteMeasure μ] {R : Set S} {f : S ≃ᵐ S}
    (hf : MeasurePreserving f μ μ) (hr : MeasurableSet R)
    (ha : ∀ᵐ x ∂μ, (∃ j : ℕ, f^[j] x ∈ R) ∨ (∃ j : ℕ, f.symm^[j] x ∈ R)) :
    ∀ᵐ x ∂μ, ∃ j : ℕ, f^[j] x ∈ R := by
  let E := {x | ∃ j : ℕ, f^[j] x ∈ R}
  have hm : MeasurableSet E := by
    simp only [E,ofPred_exists]
    exact MeasurableSet.iUnion fun j => f.measurable.iterate j hr
  have he (j : ℕ) : ∀ᵐ x ∂μ, x ∈ E → f^[j] x ∈ E := by
    have hs : f^[j] ⁻¹' E ⊆ E := by
      rintro x ⟨k,hk⟩
      exact ⟨k+j,by rwa [iterate_add_apply]⟩
    have hp : E ≤ᵐ[μ] f^[j] ⁻¹' E := by
      rw [ae_subset,measure_sdiff hs ((f.measurable.iterate j hm).nullMeasurableSet)
        (measure_ne_top _ _),(hf.iterate j).measure_preimage hm.nullMeasurableSet,tsub_self]
    exact hp
  have hi := MeasurePreserving.symm f hf
  filter_upwards [ha,ae_all_iff.mpr fun j => (hi.iterate j).quasiMeasurePreserving.ae (he j)]
    with x hx h
  rcases hx with hx | ⟨j,hj⟩
  · exact hx
  · have hw := h j ⟨0,hj⟩
    rwa [LeftInverse.iterate f.apply_symm_apply j x] at hw

end Flows.Framework

import Flows.Billiards3D.Rectangles.DensPreserves

/-! # DensRestricted -/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Density
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- An upper measure bound for an involution on
an invariant set yields both pointwise comparisons almost
everywhere on that set. -/
theorem restricted {e : X → X} {s : Set X} {f : X → ℝ≥0∞} {K : ℝ≥0∞}
    (hm : MeasurePreserving e μ μ) (hi : Function.Involutive e)
    (hs : MeasurableSet s) (he : e ⁻¹' s = s) (hf : Measurable f)
    (h : ((μ.withDensity f).restrict s).map e ≤ K • (μ.withDensity f).restrict s) :
    ∀ᵐ x ∂μ, x ∈ s → f (e x) ≤ K*f x ∧ f x ≤ K*f (e x) := by
  have hr : MeasurePreserving e (μ.restrict s) (μ.restrict s) := by
    refine ⟨hm.measurable,?_⟩
    simpa only [hm.map_eq,he] using (Measure.restrict_map (μ := μ) hm.measurable hs).symm
  rw [restrict_withDensity hs,← withDensity_smul K hf] at h
  have hp : f ∘ e ≤ᵐ[μ.restrict s] K • f := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hf.comp hm.measurable)
      (fun a ha _ => ?_)
    have h' := h a
    rw [Measure.map_apply hm.measurable ha,withDensity_apply _ (hm.measurable ha),
      withDensity_apply _ ha] at h'
    have hl := hr.setLIntegral_comp_preimage ha (hf.comp hm.measurable)
    have hi' (x : X) : e (e x) = x := hi x
    simp only [Function.comp_apply,hi'] at hl
    exact hl.symm.le.trans h'
  rw [← ae_restrict_iff' hs]
  filter_upwards [hp,hr.quasiMeasurePreserving.ae hp] with x hx hx'
  refine ⟨hx,?_⟩
  change f (e (e x)) ≤ K*f (e x) at hx'
  rwa [hi x] at hx'

end Flows.Billiards3D.Section.Density

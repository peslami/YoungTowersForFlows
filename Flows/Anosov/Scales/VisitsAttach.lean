module

public import Flows.Anosov.Scales.VisitsDisplacement

/-! # Attaching a starting label to a family of measures -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Records

open MeasurableSpace
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {T : X → Measure Y}

/-- Measurable attachment.
Check measurability on the generating rectangles. -/
theorem measurable_attach (h : Measurable T) [∀ x, IsFiniteMeasure (T x)] :
    Measurable (fun x => (T x).map (Prod.mk x)) := by
  apply Measurable.measure_of_isPiSystem generateFrom_prod.symm isPiSystem_prod
  · rintro _ ⟨U,hU,V,hV,rfl⟩
    have he (x : X) : (T x).map (Prod.mk x) (U ×ˢ V) = U.indicator (fun x => T x V) x := by
      rw [Measure.map_apply measurable_prodMk_left (hU.prod hV)]
      by_cases hx : x ∈ U <;> simp [hx]
    simp_rw [he]
    exact ((Measure.measurable_coe hV).comp h).indicator hU
  · simp_rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,preimage_univ]
    exact (Measure.measurable_coe MeasurableSet.univ).comp h

/-- Attachment almost everywhere.
Restrict to the full measure set of labels with unit mass. -/
theorem attach_ae {ν : Measure X} (h : Measurable T)
    (hf : ∀ᵐ x ∂ν, T x univ = 1) :
    AEMeasurable (fun x => (T x).map (Prod.mk x)) ν := by
  let D := {x | T x univ = 1}
  have hd : MeasurableSet D :=
    measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp h) measurable_const
  have ht (x : X) : IsFiniteMeasure (D.indicator T x) := by
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      exact ⟨by rw [show T x univ = 1 from hx]; exact ENNReal.one_lt_top⟩
    rw [indicator_of_notMem hx]
    infer_instance
  apply (measurable_attach (h.indicator hd)).aemeasurable.congr
  filter_upwards [hf] with x hx
  rw [indicator_of_mem (show x ∈ D from hx)]

/-- Total joint mass.
Integrate the weight over the initial set. -/
theorem joint_mass {ν : Measure ℝ} {S : ℝ → Measure (ℝ × ℝ × ℝ)}
    {w : ℝ → ℝ} {Z : Set ℝ} (h : Measurable S)
    (hf : ∀ᵐ x ∂ν.restrict Z, S x univ = 1) (hw : Integrable w ν) (hn : ∀ᵐ x ∂ν, 0 ≤ w x) :
    displacementJoint ν Z w S univ = ENNReal.ofReal (∫ x in Z, w x ∂ν) := by
  have hs : ∀ᵐ x ∂initialWeight ν w Z, S x univ = 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le hf
  have he : (fun x => (S x).map (Prod.mk x) univ) =ᵐ[initialWeight ν w Z] fun _ => 1 := by
    filter_upwards [hs] with x hx
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,preimage_univ,hx]
  rw [displacementJoint,Measure.bind_apply MeasurableSet.univ (attach_ae h hs),
    lintegral_congr_ae he,lintegral_const,one_mul,initial_apply MeasurableSet.univ hw hn,
    univ_inter]

end Flows.Anosov.Visits

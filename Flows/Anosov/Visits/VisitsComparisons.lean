module

public import Flows.Anosov.Visits.VisitsTriple
public import Flows.Anosov.Passages.VisitsDensity

/-! # Comparison of ambient and coordinate integrals -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Flow Transverse
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {b : Chart M}
    {I J T : Set ℝ} {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ}
    {H : ℝ × ℝ → ℝ} {c C : ℝ}
    [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ]

omit [ChartedSpace Space M] in
/-- Integral comparison.
Transfer integrability and the two density bounds between the box and the product. -/
theorem compare_integral (hb : InBox μ b m) (h : Density m ν σ I J H c C)
    (hi : MeasurableSet I) (hj : MeasurableSet J) (ht : MeasurableSet T)
    (hd : (I ×ˢ J) ×ˢ T ⊆ b.target) (hf : Integrable F μ) (hp : ∀ x, 0 ≤ F x) :
    let L := ((ν.restrict I).prod (σ.restrict J)).prod (volume.restrict T)
    let E := b.symm '' ((I ×ˢ J) ×ˢ T)
    Integrable (F ∘ b.symm) L ∧
    c * (∫ z, F (b.symm z) ∂L) ≤ ∫ x, F x ∂μ ∧
    (∫ x in E, F x ∂μ) ≤ C * ∫ z, F (b.symm z) ∂L := by
  let D := (I ×ˢ J) ×ˢ T
  let E := b.symm '' D
  let W := (m.prod volume).restrict D
  let L := ((ν.restrict I).prod (σ.restrict J)).prod (volume.restrict T)
  have hm : MeasurableSet D := (hi.prod hj).prod ht
  have ha : AEMeasurable b.symm W := (b.symm.continuousOn.mono hd).aemeasurable hm
  have he : W.map b.symm = μ.restrict E := transport hb hd hm
  have hi' : Integrable F (W.map b.symm) := he.symm ▸ hf.restrict
  have hw := hi'.comp_aemeasurable ha
  have he' : (∫ x in E, F x ∂μ) = ∫ z, F (b.symm z) ∂W := by
    rw [← he,integral_map ha hi'.aestronglyMeasurable]
  obtain ⟨hl,hu⟩ := compare h hi hj ht
  have hf' : Integrable (F ∘ b.symm) L :=
    (integrable_smul_measure (ENNReal.ofReal_pos.mpr h.lower).ne' ENNReal.ofReal_ne_top).mp
      (hw.mono_measure hl)
  have ha' : ∀ z, 0 ≤ (F ∘ b.symm) z := fun z => hp _
  refine ⟨hf',?_,?_⟩
  · refine le_trans ?_ (integral_mono_measure (μ := μ.restrict E) Measure.restrict_le_self
      (ae_of_all _ hp) hf)
    rw [he']
    have hg := integral_mono_measure hl (ae_of_all _ ha') hw
    rw [integral_smul_measure,ENNReal.toReal_ofReal h.lower.le,smul_eq_mul] at hg
    exact hg
  change (∫ x in E, F x ∂μ) ≤ _
  rw [he']
  have hg := integral_mono_measure hu (ae_of_all _ ha') (hf'.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal h.upper.le,smul_eq_mul] at hg
  exact hg


end Flows.Anosov.Visits

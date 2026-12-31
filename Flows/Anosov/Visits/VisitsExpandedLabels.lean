module

public import Flows.Anosov.Visits.VisitsCommonExponent
public import Flows.Anosov.Passages.PassageLength

/-! # Contraction of labels from terminal geometry -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology NNReal
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F χ : M → ℝ} {K : ℝ≥0} {φ : ℝ → ℝ} {B H η a τ C : ℝ}
open Transverse Flow
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {r k t c : ℝ} {P : Measure M → Prop}
    {Q : Set ℝ} {γ : ℝ → M}

/-- Terminal arc.
Join the images of every two points along a short strong unstable arc. -/
def TerminalArc (A : Flow M) (γ : ℝ → M) (Q : Set ℝ) (t r : ℝ) :=
  ∀ u ∈ Q, ∀ v ∈ Q, ∃ g : ℝ → M, Passage.Tangent A.unstable g ∧
    g 0 = A.act t (γ u) ∧ g 1 = A.act t (γ v) ∧ Passage.length A g ≤ ENNReal.ofReal r

omit [MeasurableSpace M] [BorelSpace M] in
/-- Backward contraction.
Use the terminal length bound at each earlier time. -/
theorem TerminalArc.back (h : TerminalArc A γ Q t r) (hr : 0 ≤ r)
    (hb : ∀ s, 0 ≤ s → Plante.Contracts A A.unstable (-s) (C*exp (-c*s))) :
    ∀ u ∈ Q, ∀ v ∈ Q, ∀ s ∈ Icc 0 t,
      dist (A.act s (γ u)) (A.act s (γ v)) ≤ (C*r)*exp (-c*(t-s)) := by
  intro u hu v hv s hs
  obtain ⟨g,hg,h₀,h₁,hl⟩ := h u hu v hv
  have hd := hg.distance (hb (t-s) (sub_nonneg.mpr hs.2)) hr hl
  rw [h₀,h₁,A.add,A.add,neg_sub,sub_add_cancel,mul_right_comm] at hd
  exact hd

omit [IsFiniteMeasure ν] in
/-- Almost everywhere comparison.
Read contraction against the normalized measure. -/
theorem TerminalArc.almost (h : TerminalArc A γ Q t r) (hr : 0 ≤ r)
    (hb : ∀ s, 0 ≤ s → Plante.Contracts A A.unstable (-s) (C*exp (-c*s)))
    (hQ : MeasurableSet Q) (hγ : AEMeasurable γ (ν.restrict Q)) {y : M}
    (hy : y ∈ γ '' Q) :
    ∀ᵐ x ∂arcMeasure ν Q γ, ∀ s ∈ Icc 0 t,
      dist (A.act s y) (A.act s x) ≤ (C*r)*exp (-c*(t-s)) := by
  obtain ⟨u,hu,rfl⟩ := hy
  refine Measure.ae_smul_measure ?_ _
  apply (ae_map_iff hγ ?_).mpr
  · filter_upwards [ae_restrict_mem hQ] with v hv
    exact h.back hr hb u hu v hv
  simp only [ofPred_forall]
  apply IsClosed.measurableSet
  refine isClosed_iInter fun s => isClosed_iInter fun _ => ?_
  exact isClosed_le (continuous_const.dist
    (A.joint.comp (continuous_const.prodMk continuous_id))) continuous_const

omit [MetricSpace M] [ChartedSpace Space M] [BorelSpace M] in
/-- Normalized mass.
Recover unit mass after normalization. -/
theorem normalized_mass (hq : ν Q ≠ 0) (hγ : AEMeasurable γ (ν.restrict Q)) :
    arcMeasure ν Q γ univ = 1 := by
  rw [arcMeasure,smul_apply,smul_eq_mul,Measure.map_apply_of_aemeasurable hγ MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,ENNReal.inv_mul_cancel hq (measure_ne_top _ _)]

omit [IsFiniteMeasure ν] in
/-- Comparison in the label coordinate.
Pull the estimate back to the initial labels. -/
theorem on_labels {L : ℝ} {ε : ℝ} (hχ : Visit χ) (hγ : AEMeasurable γ (ν.restrict Q))
    (h : (∫⁻ x, weight A χ a ε x ^ 2 ∂arcMeasure ν Q γ) ≤
      (⨅ y : γ '' Q, weight A χ a ε y ^ 2) * ENNReal.ofReal L) :
    (∫⁻ x, weight A χ a ε (γ x) ^ 2 ∂((ν Q)⁻¹ • ν.restrict Q)) ≤
      (⨅ y : Q, weight A χ a ε (γ y) ^ 2) * ENNReal.ofReal L := by
  have hm := (hχ.weight_measurable A a ε).pow_const 2
  rw [arcMeasure,lintegral_smul_measure,lintegral_map' hm.aemeasurable hγ] at h
  rw [lintegral_smul_measure]
  refine h.trans (mul_le_mul_left (le_iInf fun y => ?_) _)
  exact iInf_le _ (⟨γ y,mem_image_of_mem γ y.property⟩ : γ '' Q)

end Flows.Anosov.Visits

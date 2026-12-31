module

public import Flows.Anosov.RelativeMotion.ScalesReverseBox
public import Flows.Anosov.Visits.VisitsMeasuredBox

/-! # Exchanging the transverse measures -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M} {U : Passage.Box A}
    {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ} {I J : Set ℝ} {c C : ℝ}
    {H : ℝ × ℝ → ℝ}

/-- Reversing the box measure.
Exchange the spatial labels and reflect the time coordinate. -/
theorem exchange_inside [IsFiniteMeasure m] (h : InBox μ U.b m) :
    InBox μ (exchange U).b (m.map Prod.swap) := by
  have hm : MeasurePreserving Prod.swap m (m.map Prod.swap) := ⟨measurable_swap,rfl⟩
  have ht : MeasurePreserving reverseLabels (m.prod volume) ((m.map Prod.swap).prod volume) :=
    hm.prod (Measure.measurePreserving_neg volume)
  intro S hs hS
  have hi : reverseLabels ⁻¹' S ⊆ U.b.target := by
    intro z hz
    have hz' : reverseLabels.symm (reverseLabels z) ∈ U.b.target := (hs hz).2
    exact (reverseLabels.symm_apply_apply z) ▸ hz'
  have he : (exchange U).b.symm '' S = U.b.symm '' (reverseLabels ⁻¹' S) := by
    ext p
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨reverseLabels.symm w,by rw [mem_preimage,reverseLabels.apply_symm_apply]; exact hw,rfl⟩
    rintro ⟨w,hw,rfl⟩
    exact ⟨reverseLabels w,hw,congrArg U.b.symm (reverseLabels.symm_apply_apply w)⟩
  rw [he,h _ hi (hS.preimage ht.measurable)]
  exact ht.measure_preimage hS.nullMeasurableSet

/-- Reversing the product density.
Exchange the two marginal factors. -/
theorem exchange_density [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (h : Density m ν σ I J H c C) :
    Density (m.map Prod.swap) σ ν J I (H ∘ Prod.swap) c C := by
  have hs : MeasurePreserving Prod.swap (σ.prod ν) (ν.prod σ) := Measure.measurePreserving_swap
  have he : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  have hpre (S T : Set ℝ) : Prod.swap ⁻¹' (S ×ˢ T) = T ×ˢ S := by
    ext x
    exact and_comm
  refine ⟨h.lower,h.upper,(fun z hz => h.bounds _ ⟨hz.2,hz.1⟩),?_,?_⟩
  · rw [← hpre]
    exact (hs.integrableOn_comp_preimage he).mpr h.integrable
  intro D hD E hE hd he'
  rw [Measure.real,Measure.map_apply measurable_swap (hd.prod he'),hpre,
    ← Measure.real, h.measure _ hE _ hD he' hd,← hs.setIntegral_preimage_emb he,hpre]
  rfl

/-- Reversed measured box.
Use the same measure on the manifold. -/
def exchange_measured (B : MeasuredBox μ U) : MeasuredBox μ (exchange U) := by
  let := B.finite
  let := B.first
  let := B.second
  exact ⟨B.m.map Prod.swap,B.σ,B.ν,inferInstance,B.second,B.first,exchange_inside B.inside,
    B.H ∘ Prod.swap,B.c,B.C,B.vertical,B.horizontal,exchange_density B.density⟩

end Flows.Anosov.Scales

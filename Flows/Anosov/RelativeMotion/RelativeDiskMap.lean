module

public import Flows.Anosov.RelativeMotion.RelativeSideOrder
public import Flows.Anosov.Passages.TransverseDiskTransfer
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Pushforward under a local flight -/

@[expose] public section
open Set Metric Filter MeasureTheory
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    {m m' : Measure (ℝ × ℝ)} {D : Set (ℝ × ℝ)} {T : ℝ} {F : ℝ × ℝ → ℝ × ℝ}

/-- Transverse image measure.
Use the transfer identity on measurable subsets of the original region. -/
theorem disk_map (U W : Passage.Box A)
    (hb : InBox μ U.b m) (he : InBox μ W.b m') (ht : MeasurePreserving (A.act T) μ μ)
    (hd : MeasurableSet D) (hc : ContinuousOn F D) (hi : InjOn F D)
    (hf : ∀ z ∈ D, disk U.b z ∈ U.outerBox ∧ U.b (disk U.b z) = (z,0) ∧
      A.act T (disk U.b z) ∈ W.outerBox ∧ (W.b (A.act T (disk U.b z))).1 = F z) :
    Measure.map F (m.restrict D) = m'.restrict (F '' D) := by
  classical
  ext s hs
  rw [Measure.map_apply_of_aemeasurable (hc.aemeasurable hd) hs,Measure.restrict_apply' hd,
    Measure.restrict_apply hs,← image_preimage_inter]
  have hm : MeasurableSet (F ⁻¹' s ∩ D) := by
    have hl := hc.measurable_piecewise (continuousOn_const (c := (0:ℝ × ℝ))) hd
    have eq : F ⁻¹' s ∩ D = D.piecewise F (fun _ => 0) ⁻¹' s ∩ D := by
      ext z
      by_cases hz : z ∈ D <;> simp [hz]
    rw [eq]
    exact (hs.preimage hl).inter hd
  refine disk_transfer U W hb he ht hm ?_ (hi.mono inter_subset_right) (fun z hz => hf z hz.2)
  rw [image_preimage_inter]
  exact hs.inter (hd.image_of_continuousOn_injOn hc hi)

end Flows.Anosov.Relative

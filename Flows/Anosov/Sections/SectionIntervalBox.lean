module

public import Flows.Anosov.Sections.SectionIntervalData
public import Flows.Anosov.Sections.SectionBoxVisit

/-! # Subrectangles of a weighted transverse chart -/

@[expose] public section
open scoped ENNReal
open Set Filter MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow Transverse Visits Passage Relative Metric Scales
open scoped NNReal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}


/-- Restriction to the two closed intervals.
Use the initial transverse measure and normalize on the smaller rectangle. -/
theorem interval_of_box (B : MeasuredBox μ U) {β : ℝ}
    (hw : Weight (labels U ×ˢ labels U) β B.H) (hβ : 0 < β)
    {I J : Set ℝ} (hi : I ⊆ labels U) (hj : J ⊆ labels U)
    (hI : OrdConnected I) (hJ : OrdConnected J)
    (hn : (interior I).Nonempty) (hn' : (interior J).Nonempty) :
    Nonempty (IntervalData B.m I J β) := by
  let _ := B.finite
  let _ := B.first
  let _ := B.second
  have h := B.density
  have hsub := Set.prod_mono hi hj
  have hd : Density B.m B.ν B.σ I J B.H B.c B.C :=
    ⟨h.lower,h.upper,fun z hz => h.bounds z (hsub hz),h.integrable.mono_set hsub,
      fun D hD R hR => h.measure D (hD.trans hi) R (hR.trans hj)⟩
  obtain ⟨c,C,K,hc,hC,hK,hb,hf⟩ := hw
  have hw' : Weight (I ×ˢ J) β B.H :=
    ⟨c,C,K,hc,hC,hK,fun z hz => hb z (hsub hz),
      fun z hz w h' => hf z (hsub hz) w (hsub h')⟩
  obtain ⟨A,η,k,L,hA,hη,hk,hL,g⟩ := B.horizontal
  obtain ⟨_,_,_,_,_,_,_,_,g'⟩ := B.vertical
  refine hd.interval_data hw' hβ hI.measurableSet hJ.measurableSet
    (g I I hI hI Subset.rfl hi hn).1 (g' J J hJ hJ Subset.rfl hj hn').1
    ⟨A,η,k,L,hA,hη,hk,hL,?_⟩
  exact fun D Q hD hQ hd hq => g D Q hD hQ hd (hq.trans hi)

end Flows.Anosov

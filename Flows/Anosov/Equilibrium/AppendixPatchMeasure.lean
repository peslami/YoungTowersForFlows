module

public import Flows.Anosov.Equilibrium.AppendixGlue

/-! # A finite measure agreeing with the coordinate products -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U V : Passage.Box A}

namespace ProductFamilies
variable [MeasurableSpace M] [BorelSpace M] (H : ProductFamilies A φ P)

/-- Product measure carried by the chart.
Restrict the coordinate product to the chart target before applying the inverse chart. -/
def chartMass (U : Passage.Box A) :=
  ((H.coordinates U).restrict U.b.target).map U.b.symm

/-- The target has finite measure.
The chart has bounded time range and finite transverse measure. -/
instance chart_finite (U : Passage.Box A) : IsFiniteMeasure (H.chartMass U) := by
  have : IsFiniteMeasure ((H.coordinates U).restrict U.b.target) := by
    obtain ⟨r,s,t,_,_,_,he⟩ := U.adapted.1
    constructor
    rw [Measure.restrict_apply_univ,he,coordinates,Measure.prod_prod,Real.volume_Ioo]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top
  unfold chartMass
  infer_instance

/-- Reading chart mass.
All sets in the chart source have the prescribed coordinate measure. -/
theorem chart_apply {Z : Set M} (hz : Z ⊆ U.b.source) (hm : MeasurableSet Z) :
    H.chartMass U Z = H.coordinates U (U.b '' Z) := by
  have he : (U.b.symm ⁻¹' Z) ∩ U.b.target = U.b '' Z := by
    ext z
    constructor
    · rintro ⟨h,hz⟩
      exact ⟨_,h,U.b.right_inv hz⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨show U.b.symm (U.b x) ∈ Z by rwa [U.b.left_inv (hz hx)],U.b.map_source (hz hx)⟩
  rw [chartMass,Measure.map_apply_of_aemeasurable
    (U.b.continuousOn_symm.aemeasurable U.b.open_target.measurableSet) hm,
    Measure.restrict_apply' U.b.open_target.measurableSet,he]

/-- A single measure on all patches.
Every patch admits the same normalization of the center measures. -/
theorem glue :
    ∃ Λ : Measure M, IsFiniteMeasure Λ ∧
      ∀ U : Passage.Box A, ∀ Z ⊆ patch U, MeasurableSet Z →
        Λ Z = H.coordinates U (U.b '' Z) := by
  let := A.compact
  have hc (q : M) : ∃ U : Passage.Box A, q ∈ patch U := by
    obtain ⟨U,hu,hz⟩ := Passage.Box.around A q
    have hi : (0:ℝ) ∈ interior (labels U) :=
      mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by linarith [U.pos]))
    refine ⟨U,hu.1,?_⟩
    change (U.b q).1 ∈ interior (labels U) ×ˢ interior (labels U)
    rw [hz]
    exact ⟨hi,hi⟩
  have he (U V : Passage.Box A) (Z : Set M) (hz : Z ⊆ patch U ∩ patch V)
      (hm : MeasurableSet Z) : H.chartMass U Z = H.chartMass V Z := by
    apply local_agreement hm
    intro q hq
    obtain ⟨W,hw,hi,h⟩ := H.near_agreement (hz hq).1 (hz hq).2
    refine ⟨W,hw,?_⟩
    intro S hs hS
    rw [H.chart_apply (fun _ hp => (hi (hs hp).2).1.1) hS,
      H.chart_apply (fun _ hp => (hi (hs hp).2).2.1) hS]
    exact h S (hs.trans inter_subset_right) hS
  obtain ⟨Λ,hΛ,h⟩ := glue_cover patch H.chartMass patch_open hc H.chart_finite he
  exact ⟨Λ,hΛ,fun U Z hz hm => (h U Z hz hm).trans
    (H.chart_apply (fun _ hp => (hz hp).1) hm)⟩

end ProductFamilies
end Flows.Anosov.Equilibrium

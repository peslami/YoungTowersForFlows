module

public import Flows.Anosov.Equilibrium.AppendixWeakEmbedded

/-! # Holonomy of embedded weak stable plaques -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flows.Anosov.Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U : Passage.Box A} {a t x y j k : ℝ}

namespace ProductFamilies
variable (H : ProductFamilies A φ P)

variable [MeasurableSpace M] [BorelSpace M] {W : Set (ℝ × ℝ)}

/-- Stable embedding and its Borel image.
Restrict the chart to a Borel domain of stable labels and times. -/
theorem Crosses.embedding (ht : Crosses U j W) (hj : j ∈ labels U) (hw : MeasurableSet W)
    (hl : MapsTo Prod.fst W (labels U)) : MeasurableEmbedding (W.domRestrict (stableChart U j)) := by
  let := A.compact
  have hs : ContinuousOn (fun y => (outer_origin U).s j y) (labels U) := by
    have hv := (height_continuous U).comp (f := fun y => (j,y))
      (continuousOn_const.prodMk continuousOn_id) (fun _ hy => ⟨hj,hy⟩)
    refine (hv.add (plaqueTime_continuous hj 0)).congr ?_
    intro y _
    simp only [Heights.s,Heights.u,Heights.D,plaqueTime,Pi.add_apply,comp_apply,uncurry,
      zero_add,Circulation.Form.difference]
  have hc : ContinuousOn (fun z : ℝ × ℝ => ((j,z.1),z.2 + (outer_origin U).s j z.1)) W :=
    (continuousOn_const.prodMk continuous_fst.continuousOn).prodMk
      (continuous_snd.continuousOn.add (hs.comp continuous_fst.continuousOn hl))
  have hp : ContinuousOn (stableChart U j) W := by
    apply (U.b.continuousOn_symm.comp hc ht).congr
    intro z hz
    rw [stableChart,Heights.oS,A.add]
    exact (U.adapted.2.2.2.1 _ _ (ht z hz)).symm
  exact hp.measurableEmbedding hw ht.left.injOn

/-- Stable measure of a label image.
The image formula also applies to subsets of a larger crossing domain. -/
theorem stable_image (hj : j ∈ labels U) (hw : MeasurableSet W)
    (hl : MapsTo Prod.fst W (labels U)) (ht : Crosses U j W)
    {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) (hi : S ⊆ W) :
    MeasurableSet (stableChart U j '' S) ∧
      H.stableMeasure U j W (stableChart U j '' S) = H.weakMeasure U j S := by
  have he := ht.embedding hj hw hl
  have hm := he.measurableSet_image' (measurable_subtype_coe hs)
  rw [image_domRestrict,inter_eq_self_of_subset_left hi] at hm
  refine ⟨hm,?_⟩
  rw [stableMeasure,he.map_apply,(MeasurableEmbedding.subtype_coe hw).comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨w,⟨u,hu,he⟩,rfl⟩
    have hu' := ht.left.injOn (hi hu) w.property he
    exact hu' ▸ hu
  intro hz
  exact ⟨⟨z,hi hz⟩,⟨z,hz,rfl⟩,rfl⟩

/-- Ambient weak stable holonomy.
The stable label is fixed and both points are on the same horizontal strong arc. -/
def theta (U : Passage.Box A) (j k : ℝ) :=
  stableChart U k ∘ slide U j k ∘ stableRead U j

omit [MeasurableSpace M] [BorelSpace M] in
/-- Action on the given plaque.
The intersection with the second transversal is reached along the strong unstable arc. -/
theorem theta_on (ht : Crosses U j W) {z : ℝ × ℝ} (hz : z ∈ W)
    (hy : z.1 ∈ labels U) (k : ℝ) :
    theta U j k (stableChart U j z) = plaquePoint U j ((k,z.1),z.2) := by
  rw [theta,comp_apply,comp_apply,ht.left hz,stableChart,stable_point,plaquePoint]
  change A.act (plaqueTime U k (slide U j k z).2 z.1) _ = _
  rw [slide_height hy]
  rfl

/-- Holonomy on the embedded weak stable plaques.
On any Borel part of the first transversal whose image lies in the second,
the logarithmic density is the backward weight with zero time shift. -/
theorem weak_transport {W' : Set (ℝ × ℝ)}
    (hj : j ∈ labels U) (hw : MeasurableSet W)
    (hl : MapsTo Prod.fst W (labels U)) (ht : Crosses U j W)
    (hk : k ∈ labels U) (hw' : MeasurableSet W')
    (hl' : MapsTo Prod.fst W' (labels U)) (ht' : Crosses U k W')
    {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) (hi : S ⊆ W)
    (hc : MapsTo (slide U j k) S W') :
    H.stableMeasure U k W' (theta U j k '' (stableChart U j '' S)) =
      ∫⁻ p in stableChart U j '' S, ENNReal.ofReal (exp (A.omegaMinus φ P p (theta U j k p) 0))
        ∂H.stableMeasure U j W := by
  have he : theta U j k '' (stableChart U j '' S) =
      stableChart U k '' (slide U j k '' S) := by
    rw [← image_comp,← image_comp]
    exact image_congr (fun z hz => by simp only [theta,comp_apply,ht.left (hi hz)])
  have hm := (H.stable_image hj hw hl ht hs hi).1
  have hn := (H.stable_image hk hw' hl' ht' ((slide_embedding hj hk).measurableSet_image' hs)
    hc.image_subset).2
  rw [he,hn,H.holonomy hj hk hs,← lintegral_indicator hm,H.stable_integral hj hw hl ht]
  have hu : ∀ f : ℝ × ℝ → ℝ≥0∞, (∫⁻ z in S, f z ∂H.weakMeasure U j) =
      ∫⁻ z in W, S.indicator f z ∂H.weakMeasure U j := by
    intro f
    rw [lintegral_indicator hs,Measure.restrict_restrict_of_subset hi]
  rw [hu]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hw] with z hz
  by_cases h : z ∈ S
  · rw [indicator_of_mem h,indicator_of_mem (mem_image_of_mem _ h),theta,
      comp_apply,comp_apply,ht.left hz]
    rfl
  have hi' : stableChart U j z ∉ stableChart U j '' S := by
    rintro ⟨u,hu,he⟩
    exact h ((ht.left.injOn (hi hu) hz he) ▸ hu)
  rw [indicator_of_notMem h,indicator_of_notMem hi']

end ProductFamilies
end Flows.Anosov.Equilibrium

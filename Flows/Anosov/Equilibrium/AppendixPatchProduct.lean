module

public import Flows.Anosov.Equilibrium.AppendixPatchRead

/-! # The normalized strong product on a smaller chart -/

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

variable {H} {Λ : Measure M}

/-- Strong product on a smaller chart.
Restrict to the two smaller label intervals. Boundary labels now lie inside
the open patch on which the glued measure is known. -/
theorem Agrees.product (h : H.Agrees Λ) {c : ℝ} (hc : 0 < c)
    (he : U.b = V.b) (hi : labels U ⊆ interior (labels V)) :
    StrongProduct (ENNReal.ofReal c • Λ) U φ P c
      ((H.first V).restrict (labels U)) ((H.second V).restrict (labels U)) := by
  obtain ⟨_,_,hα,hφ⟩ := H.regular
  obtain ⟨ho,hd,hu⟩ := same_origins he
  intro S hs hl ht
  have hm : MapsTo Prod.fst S (interior (labels V) ×ˢ interior (labels V)) :=
    hl.mono_right (prod_mono hi hi)
  rw [hu,he] at ht
  have hk : (fun z : Coordinates => A.act z.2 ((outer_origin U).oU z.1.1 z.1.2)) =
      (fun z : Coordinates => A.act z.2 ((outer_origin V).oU z.1.1 z.1.2)) := by rw [ho]
  rw [hk,smul_apply,smul_eq_mul,h.strong_source hs hm ht,
    coordinates,transverse,prod_withDensity_left (H.weight_meas V),withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,Measure.prod_restrict]
  have hr : (((H.first V).prod (H.second V)).restrict (labels U ×ˢ labels U)).prod
      (volume : Measure ℝ) = (((H.first V).prod (H.second V)).prod volume).restrict
        ((labels U ×ˢ labels U) ×ˢ univ) := by
    rw [← Measure.prod_restrict (labels U ×ˢ labels U) (univ : Set ℝ),Measure.restrict_univ]
  rw [hr,Measure.restrict_restrict_of_subset (show S ⊆ (labels U ×ˢ labels U) ×ˢ univ from
    fun z hz => ⟨hl hz,mem_univ z.2⟩)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with z hz
  have hv : z.1 ∈ labels V ×ˢ labels V :=
    ⟨interior_subset (hm hz).1,interior_subset (hm hz).2⟩
  rw [strong_eq_weight (U := U) hφ hα (hl hz),ENNReal.ofReal_mul hc.le,boxWeight,indicator_of_mem hv]
  simp only [boxLog]
  rw [ho,hd]

end ProductFamilies
end Flows.Anosov.Equilibrium

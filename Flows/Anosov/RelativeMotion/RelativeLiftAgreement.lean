module

public import Flows.Anosov.RelativeMotion.RelativeLiftDisk

/-! # Agreement of lifted densities -/

@[expose] public section
open Set Metric Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Visits Flows.Anosov.Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {U W : Passage.Box A} {V : Volume M}
    {B : MeasuredBox μ U} {C : MeasuredBox μ W} {D : SignedDisk V B} {E : SignedDisk V C}
    {a b c d : ℝ}
    {p : M}

/-- Region of a signed disk.
Restrict the flow box to the interior of the chosen rectangle. -/
def SignedDisk.region (D : SignedDisk V B) :=
  U.core ∩ U.b ⁻¹' (Prod.fst ⁻¹' (Ioo D.u D.v ×ˢ Ioo D.w D.z))

/-- Lift of a density.
Read the transverse coordinates on the chart source. -/
def SignedDisk.lift (D : SignedDisk V B) (p : M) :=
  D.f ((U.b.source.indicator U.b p).1)

omit [BorelSpace M] in
/-- Open region.
Apply continuity on the chart source. -/
theorem SignedDisk.open_region (D : SignedDisk V B) : IsOpen D.region := by
  change IsOpen ((U.b.source ∩ U.b ⁻¹' ball 0 U.r) ∩ U.b ⁻¹' _)
  rw [inter_assoc,← preimage_inter]
  exact U.b.isOpen_inter_preimage
    (isOpen_ball.inter ((isOpen_Ioo.prod isOpen_Ioo).preimage continuous_fst))

omit [BorelSpace M] in
/-- Value in coordinates.
Remove the indicator on the source. -/
theorem SignedDisk.lift_eq (D : SignedDisk V B) (hp : p ∈ U.b.source) :
    D.lift p = D.f (U.b p).1 := by
  rw [lift,indicator_of_mem hp]

/-- Measurability.
Compose with the measurable extension of the chart. -/
theorem SignedDisk.measurable_lift (D : SignedDisk V B) : Measurable D.lift := by
  classical
  have h : Measurable (U.b.source.indicator U.b) :=
    U.b.continuousOn.measurable_piecewise continuousOn_const U.b.open_source.measurableSet
  exact D.measurable.comp (measurable_fst.comp h)

/-- Agreement on overlaps.
Lift local agreement and use a countable cover. -/
theorem SignedDisk.agree (D : SignedDisk V B) (E : SignedDisk V C)
    (hv : Reference A V) (hp : ∀ t, MeasurePreserving (A.act t) μ μ) :
    ∀ᵐ q ∂μ, q ∈ D.region ∩ E.region → D.lift q = E.lift q := by
  let := A.compact
  refine ae_of_near ?_
  intro p hs
  have hu : p ∈ U.core := hs.1.1
  have hw : p ∈ W.core := hs.2.1
  obtain ⟨H,hi,hf⟩ := change_at (D := D) (E := E) hv hu hw hs.1.2 hs.2.2
  have h : ∀ᶠ q in 𝓝 p, q ∈ U.b.source ∧ q ∈ W.b.source ∧
      (U.b q).1 ∈ Icc H.a H.b ×ˢ Icc H.c H.d ∧
      (W.b q).1 = Prod.map H.f H.g (U.b q).1 := by
    have hc := U.b.continuousAt hu.1
    filter_upwards [U.b.open_source.mem_nhds hu.1,W.b.open_source.mem_nhds hw.1,
      hc.fst ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hi),hc.eventually hf] with q hq hq' hq₀ hq₁
    rw [U.b.left_inv hq] at hq₁
    exact ⟨hq,hq',prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq₀,hq₁⟩
  obtain ⟨s,hh,ho,hs⟩ := _root_.mem_nhds_iff.mp h
  refine ⟨s,ho,hs,?_⟩
  have ha := (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).mp (H.agree (hp _))
  filter_upwards [ae_in_chart B.inside ha] with q hq hq'
  obtain ⟨hu,hw,hi,he⟩ := hh hq'
  rw [D.lift_eq hu,E.lift_eq hw,he]
  exact hq hu hi

end Flows.Anosov.Relative

module

public import Flows.Anosov.RelativeMotion.RelativeChangeAt
public import Flows.Anosov.Passages.TransverseInvariant
public import Flows.Anosov.Visits.VisitsMeasuredBox
public import Flows.Anosov.Passages.VisitsDensity

/-! # Lifting transverse identities -/

@[expose] public section
open Set Metric Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Visits Flows.Anosov.Flow Passage Transverse
variable {M : Type} [MetricSpace M] [MeasurableSpace M] {μ : Measure M}

/-- Local to global.
Reduce the open cover to a countable family. -/
theorem ae_of_near [SecondCountableTopology M] {S : Set M} {P : M → Prop}
    (h : ∀ p ∈ S, ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ᵐ q ∂μ, q ∈ U → P q) :
    ∀ᵐ q ∂μ, q ∈ S → P q := by
  choose U ho hu ha using fun p : S => h p p.2
  obtain ⟨T,hT,he⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  have hg : ∀ᵐ q ∂μ, ∀ i ∈ T, q ∈ U i → P q := (ae_ball_iff hT).mpr fun i _ => ha i
  filter_upwards [hg] with q hq hq'
  have hi : q ∈ ⋃ i, U i := mem_iUnion.mpr ⟨⟨q,hq'⟩,hu _⟩
  rw [← he] at hi
  obtain ⟨i,hi,h'⟩ := mem_iUnion₂.mp hi
  exact hq i hi h'

variable [BorelSpace M] {b : Flow.Chart M} {m : Measure (ℝ × ℝ)}

/-- Coordinate product.
Restrict the transverse and time product to the chart target. -/
theorem coordinate_product (hb : InBox μ b m) :
    coordinateMeasure μ b = (m.prod volume).restrict b.target := by
  ext S hs
  rw [← Measure.restrict_eq_self_of_ae_mem (coordinate_target μ b),
    Measure.restrict_apply hs,Measure.restrict_apply hs,
    coordinate_read μ inter_subset_right (hs.inter b.open_target.measurableSet),
    hb _ inter_subset_right (hs.inter b.open_target.measurableSet)]

/-- Lifting a full measure set.
Use the first coordinate of the product measure. -/
theorem ae_in_chart (hb : InBox μ b m) {P : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂m, P z) :
    ∀ᵐ p ∂μ, p ∈ b.source → P (b p).1 := by
  have hp : ∀ᵐ z ∂coordinateMeasure μ b, P z.1 := by
    rw [coordinate_product hb]
    exact ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)
  exact (ae_restrict_iff' b.open_source.measurableSet).mp
    (ae_of_ae_map (b.continuousOn.aemeasurable b.open_source.measurableSet) hp)

variable [ChartedSpace Space M] {A : Flow M} {U : Passage.Box A}

/-- Descending to the disk.
Integrate over a positive interval of time. -/
theorem ae_from_chart (B : MeasuredBox μ U) {S : Set (ℝ × ℝ)} (hs : MeasurableSet S)
    (hi : S ⊆ ball 0 U.r) {P : ℝ × ℝ → Prop}
    (h : ∀ᵐ p ∂μ, p ∈ U.core → (U.b p).1 ∈ S → P (U.b p).1) :
    ∀ᵐ z ∂B.m.restrict S, P z := by
  let := B.finite
  let T := ball (0:ℝ) U.r
  let D := S ×ˢ T
  have hm : MeasurableSet D := hs.prod measurableSet_ball
  have hd : D ⊆ ball (0:Coordinates) U.r := by
    intro z hz
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (mem_ball.mp (hi hz.1)) (mem_ball.mp hz.2)
  have hb : D ⊆ U.b.target := hd.trans (ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith [U.pos] : U.r ≤ 2*U.r)).trans U.outer))
  let m := (B.m.prod volume).restrict D
  have he : m.map U.b.symm = μ.restrict (U.b.symm '' D) := Visits.transport B.inside hb hm
  have hh : ∀ᵐ p ∂m.map U.b.symm, p ∈ U.core → (U.b p).1 ∈ S → P (U.b p).1 :=
    by rw [he]; exact ae_restrict_of_ae h
  have hc : AEMeasurable U.b.symm m := (U.b.symm.continuousOn.mono hb).aemeasurable hm
  have hg : ∀ᵐ z ∂m, P z.1 := by
    filter_upwards [ae_of_ae_map hc hh,ae_restrict_mem hm] with z hz hz'
    have hu : U.b.symm z ∈ U.core := by
      refine ⟨U.b.map_target (hb hz'),?_⟩
      change U.b (U.b.symm z) ∈ ball 0 U.r
      rw [U.b.right_inv (hb hz')]
      exact hd hz'
    specialize hz hu
    rw [U.b.right_inv (hb hz')] at hz
    exact hz hz'.1
  have ht : volume T ≠ 0 := (measure_ball_pos volume _ U.pos).ne'
  let : NeZero (volume.restrict T) := ⟨fun h => ht (Measure.restrict_eq_zero.mp h)⟩
  unfold m D at hg
  rw [← Measure.prod_restrict] at hg
  filter_upwards [Measure.ae_ae_of_ae_prod hg] with z hz using hz.exists.choose_spec

end Flows.Anosov.Relative

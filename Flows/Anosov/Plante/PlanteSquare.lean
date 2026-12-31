module

public import Flows.Anosov.Plante.PlanteNoCompact

/-! # Compact squares and their central plaques -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}

section
open Axis

/-- Coordinate pair.
Order two entries according to the selected direction. -/
def Axis.pair : Axis → ℝ → ℝ → ℝ × ℝ
  | stable, x, y => (y,x)
  | unstable, x, y => (x,y)

/-- Continuity of the label.
Use continuity of the appropriate projection. -/
theorem Axis.label_continuous (a : Axis) : Continuous a.label := by
  cases a
  · exact continuous_fst
  exact continuous_snd

/-- Reconstruction.
Recover both entries from the two projections. -/
@[simp] theorem Axis.pair_eq (a : Axis) (u : ℝ × ℝ) : a.pair (a.along u) (a.label u) = u := by
  cases a <;> rfl

/-- Label of a pair.
Read the transverse component. -/
@[simp] theorem Axis.pair_label (a : Axis) (x y : ℝ) : a.label (a.pair x y) = y := by
  cases a <;> rfl

/-- Longitudinal coordinate of a pair.
Read the coordinate along the chosen axis. -/
@[simp] theorem Axis.pair_along (a : Axis) (x y : ℝ) : a.along (a.pair x y) = x := by
  cases a <;> rfl

/-- Varying the longitudinal coordinate.
Pair a variable coordinate with a fixed label. -/
theorem Axis.pair_continuous (a : Axis) (y : ℝ) : Continuous (fun x => a.pair x y) := by
  cases a
  · exact continuous_const.prodMk continuous_id
  exact continuous_id.prodMk continuous_const

/-- Distance in adapted coordinates.
Express the maximum norm using the two projections. -/
theorem Axis.metric (a : Axis) (u v : ℝ × ℝ) :
    dist u v = max (dist (a.along u) (a.along v)) (dist (a.label u) (a.label v)) := by
  cases a
  · exact (Prod.dist_eq).trans (max_comm _ _)
  exact Prod.dist_eq

end

/-- Coordinate square.
Place a closed coordinate ball inside a section chart. -/
structure Square (G : F.Integral) where
  d : G.Transverse
  z : ℝ × ℝ
  r : ℝ
  pos : 0 < r
  inside : closedBall z r ⊆ d.domain

section
open Square
variable (Q : G.Square) (a : Axis) {x : G.level 0}

/-- Closed square.
Take the preimage of the closed ball within the chart. -/
def Square.region : Set (G.level 0) := Q.d.chart.source ∩ Q.d.chart ⁻¹' closedBall Q.z Q.r

/-- Open square.
Take the preimage of the open ball within the chart. -/
def Square.core : Set (G.level 0) := Q.d.chart.source ∩ Q.d.chart ⁻¹' ball Q.z Q.r

/-- Openness.
Use continuity on the source of the chart. -/
theorem Square.opened : IsOpen Q.core := Q.d.chart.isOpen_inter_preimage isOpen_ball

/-- Inclusion of the open square.
Apply the inclusion of the open ball in the closed ball. -/
theorem Square.core_sub : Q.core ⊆ Q.region :=
  fun _ h => ⟨h.1,ball_subset_closedBall h.2⟩

/-- Compactness of the square.
Use the continuous parametrization of the closed ball. -/
theorem Square.compact : IsCompact Q.region := by
  unfold region
  rw [← Q.d.chart.symm_image_eq_source_inter_preimage Q.inside]
  exact (isCompact_closedBall _ _).image_of_continuousOn
    (Q.d.chart.continuousOn_symm.mono Q.inside)

/-- Closedness of the square.
Use compactness in the section. -/
theorem Square.closed : IsClosed Q.region := Q.compact.isClosed

/-- Local squares.
Choose a small coordinate ball centered at the prescribed point. -/
theorem Square.nearby (x : G.level 0) : ∃ Q : G.Square, x ∈ Q.core := by
  obtain ⟨d,hx⟩ := G.transverse x
  have h : x ∈ d.chart.source := hx
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (d.chart.open_target.mem_nhds (d.chart.map_source h))
  exact ⟨⟨d,d.chart x,r,hr,hs⟩,h,mem_ball_self (x := d.chart x) hr⟩

/-- Finite cover.
Use compactness of the section for the cover by open squares. -/
theorem Square.covers (G : F.Integral) : ∃ s : Finset G.Square, ∀ x, ∃ Q ∈ s, x ∈ Q.core := by
  let := isCompact_iff_compactSpace.mp (G.level_compact 0)
  obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover (fun Q : G.Square => Q.core) opened
    (fun x _ => mem_iUnion.mpr (nearby x))
  refine ⟨s,fun x => ?_⟩
  obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp (h (mem_univ x))
  exact ⟨y,hy,hx⟩

/-- Label of a point.
Read the transverse coordinate in the square. -/
def Square.coord (x : G.level 0) := a.label (Q.d.chart x)

/-- Continuity of the label.
Compose the coordinate projection with the chart. -/
theorem Square.continuous (hx : x ∈ Q.region) : ContinuousAt (Q.coord a) x :=
  a.label_continuous.continuousAt.comp (Q.d.chart.continuousAt hx.1)

/-- Central segment.
Hold the transverse label of the center fixed. -/
def Square.segment (t : ℝ) := Q.d.point (a.pair t (a.label Q.z))

/-- Membership of the segment.
Use the maximum norm on the coordinate plane. -/
theorem Square.segment_mem {t : ℝ} (ht : t ∈ closedBall (a.along Q.z) Q.r) :
    Q.segment a t ∈ Q.region ∧
    Q.d.chart (Q.segment a t) = a.pair t (a.label Q.z) := by
  have h : a.pair t (a.label Q.z) ∈ closedBall Q.z Q.r := by
    rw [mem_closedBall,a.metric,a.pair_along,a.pair_label,dist_self]
    exact max_le (mem_closedBall.mp ht) Q.pos.le
  have he := Q.d.chart.right_inv (Q.inside h)
  exact ⟨⟨Q.d.chart.map_target (Q.inside h),by
    change Q.d.chart (Q.d.chart.symm (a.pair t (a.label Q.z))) ∈ closedBall Q.z Q.r
    rwa [he]⟩,he⟩

/-- Central plaque.
Include both endpoints of the segment in the square. -/
def Square.plaque := {x ∈ Q.region | Q.coord a x = a.label Q.z}

/-- Closedness of the plaque.
Use the label equation inside the closed region. -/
theorem Square.plaque_closed : IsClosed (Q.plaque a) :=
  (show ContinuousOn (Q.coord a) Q.region from fun _ h =>
    (Q.continuous a h).continuousWithinAt).preimage_isClosed_of_isClosed
      Q.closed (isClosed_singleton (x := a.label Q.z))

/-- Infinitely many points.
Parametrize the plaque injectively by a nondegenerate interval. -/
theorem Square.plaque_infinite : (Q.plaque a).Infinite := by
  let c := a.along Q.z
  have hs : Ioo (c-Q.r) (c+Q.r) ⊆ closedBall c Q.r := by
    rw [Real.closedBall_eq_Icc]
    exact Ioo_subset_Icc_self
  have h : (closedBall c Q.r).Infinite :=
    (Ioo_infinite (by linarith [Q.pos] : c-Q.r < c+Q.r)).mono hs
  have hi : InjOn (Q.segment a) (closedBall c Q.r) := by
    intro s hs t ht he
    have hf := congrArg (fun x => a.along (Q.d.chart x)) he
    simpa only [(Q.segment_mem a hs).2,(Q.segment_mem a ht).2,a.pair_along] using hf
  refine (h.image hi).mono ?_
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨(Q.segment_mem a ht).1,by rw [coord,(Q.segment_mem a ht).2,a.pair_label]⟩

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral

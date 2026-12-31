module

public import Flows.Anosov.RelativeMotion.RelativeSignedDisk
public import Flows.Anosov.RelativeMotion.RelativeWitness

/-! # Reference arcs through arbitrary interior points -/

@[expose] public section
open Set Metric Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flows.Anosov.Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A} {p : M} {σ x y : ℝ}

/-- Continuity of the reference height.
Restrict to a neighborhood of the given label. -/
theorem reference_height (U : Passage.Box A)
    (hx : x ∈ ball (0:ℝ) U.r) (hy : y ∈ ball (0:ℝ) U.r) :
    ContinuousAt (fun t => U.toWindow.heights.u t y) x := by
  let I := ball (0:ℝ) U.r
  have hi : I ⊆ uIcc (-U.r) U.r := by
    intro t ht
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt] at ht
    exact Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩
  have ha : -U.r ∈ labels U := by
    rw [labels,mem_closedBall,Real.dist_eq,sub_zero,abs_neg,abs_of_pos U.pos]
    linarith [U.pos]
  have hb : U.r ∈ labels U := by
    rw [labels,mem_closedBall,Real.dist_eq,sub_zero,abs_of_pos U.pos]
    linarith [U.pos]
  have h := intervalIntegral.continuousOn_primitive_interval'
    ((sides U).horizontal _ ha _ hb y (inner_labels U hy)) (hi (mem_ball_self U.pos))
  exact continuousAt_const.sub ((h.mono hi).continuousAt (isOpen_ball.mem_nhds hx))

/-- Arc coordinates.
Read the time coordinate including the common phase. -/
theorem TestArc.coordinates (R : TestArc P) (hx : x ∈ R.I) :
    R.point x ∈ R.U.b.source ∧
    R.U.b (R.point x) = ((x,R.y),R.s + R.U.toWindow.heights.u x R.y) := by
  have h := R.height x hx
  have he : R.point x = R.U.b.symm ((x,R.y),R.s + R.U.toWindow.heights.u x R.y) :=
    (R.point_eq x).trans (R.U.adapted.2.2.2.1 _ _ h).symm
  rw [he]
  exact ⟨R.U.b.map_target h,R.U.b.right_inv h⟩

/-- Reference arc through a point.
Choose the stable side inside the prescribed radius. -/
theorem Parameters.through (P : Parameters A) (hU : U ∈ P.s)
    (hp : p ∈ U.core) (hσ : 0 < σ) :
    ∃ R : TestArc P, R.U = U ∧ R.y = (U.b p).1.2 ∧ (U.b p).1.1 ∈ interior R.I ∧
      R.y ∈ interior R.J ∧ R.point (U.b p).1.1 = p ∧ Icc R.a R.b ⊆ ball R.y σ := by
  let x := (U.b p).1.1
  let y := (U.b p).1.2
  let s := (U.b p).2 - U.toWindow.heights.u x y
  let F (t : ℝ) : Coordinates := ((t,y),s + U.toWindow.heights.u t y)
  have he : F x = U.b p := by simp [F,s,x,y]
  have h : U.b p ∈ ball (0:Coordinates) U.r := hp.2
  simp only [mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,max_lt_iff] at h
  have hx : x ∈ ball (0:ℝ) U.r := h.1.1
  have hy : y ∈ ball (0:ℝ) U.r := h.1.2
  have hc : ContinuousAt F x :=
    (continuousAt_id.prodMk continuousAt_const).prodMk
      (continuousAt_const.add (reference_height U hx hy))
  have hm : F x ∈ U.b.target := he.symm ▸ U.b.map_source hp.1
  obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds hx)
    (hc (U.b.open_target.mem_nhds hm)))
  obtain ⟨a,b,hy',hj,_⟩ := around_label hσ (isOpen_ball.inter isOpen_ball)
    (show y ∈ ball (0:ℝ) U.r ∩ ball y σ from ⟨hy,mem_ball_self hσ⟩)
  have hI := hi.trans inter_subset_left
  have hJ := hj.trans inter_subset_left
  obtain ⟨W,hW⟩ := (P.limits U hU _ hI _ hJ ordConnected_Icc y (Ioo_subset_Icc_self hy')).1
  let R : TestArc P := ⟨U,hU,ball x r,convex_iff_ordConnected.mp (convex_ball _ _),hI,
    a,b,hy'.1.trans hy'.2,hJ,Ioo a b,ordConnected_Ioo,Subset.rfl,y,hy',s,
    fun _ ht => (hi ht).2,W,hW⟩
  have h₀ := R.coordinates (x := x) (mem_ball_self hr)
  refine ⟨R,rfl,rfl,mem_interior_iff_mem_nhds.mpr (ball_mem_nhds x hr),
    mem_interior_iff_mem_nhds.mpr (isOpen_Ioo.mem_nhds hy'),?_,hj.trans inter_subset_right⟩
  exact U.b.injOn h₀.1 hp.1 (h₀.2.trans he)

end Flows.Anosov.Relative

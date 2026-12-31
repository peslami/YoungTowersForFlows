module

public import Flows.Anosov.Equilibrium.AppendixProjectedOrigins

/-! # Injective changes of labels on a compact neighborhood -/

@[expose] public section
open Set Real MeasureTheory Function Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flow Passage Relative Visits Equilibrium
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U V : Passage.Box A} {T r x y z w : ℝ} {p : ℝ × ℝ}
local notation "f" => firstMap A U.b V.b T (p,0)
local notation "g" => secondMap A U.b V.b T (p,0)

namespace LabelProjection
variable (H : LabelProjection U V T p r)
include H

/-- Injective labels on a neighborhood.
Project back on a convex neighborhood of the terminal point. No choice
of orientation is needed on either of the two intervals. -/
theorem smaller :
    ∃ s ∈ Ioo 0 r, InjOn f (closedBall p.1 s) ∧ InjOn g (closedBall p.2 s) := by
  have hm := H.flight (mem_ball_self H.pos)
  have hc := (flight_regular (U := U) (W := V) hm).continuousAt
  obtain ⟨d,hd,hh⟩ := Metric.isOpen_iff.mp (open_domain A V.b U.b (-T))
    _ (reverse_flight hm).1
  obtain ⟨s,hs,hk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hc (ball_mem_nhds _ hd))
  obtain ⟨l,hl,hl'⟩ := exists_between (lt_min hs H.pos)
  obtain ⟨hls,hlr⟩ := lt_min_iff.mp hl'
  have hc' {u v : Coordinates} (hu : u ∈ closedBall (p,0) l)
      (hv : v ∈ closedBall (p,0) l) :
      ((Passage.flight A U.b V.b T u).1.1 = (Passage.flight A U.b V.b T v).1.1 → u.1.1 = v.1.1) ∧
      ((Passage.flight A U.b V.b T u).1.2 = (Passage.flight A U.b V.b T v).1.2 → u.1.2 = v.1.2) := by
    have h := Passage.labels V.adapted U.adapted (convex_ball _ _) hh
      (hk (closedBall_subset_closedBall hls.le hu)) (hk (closedBall_subset_closedBall hls.le hv))
    rwa [(reverse_flight (H.flight (closedBall_subset_ball hlr hu))).2,
      (reverse_flight (H.flight (closedBall_subset_ball hlr hv))).2] at h
  have hq {u v : ℝ} (hu : u ∈ closedBall p.1 l) (hv : v ∈ closedBall p.2 l) :
      ((u,v),(0:ℝ)) ∈ closedBall (p,0) l := by
    rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq,dist_self]
    exact max_le (max_le hu hv) hl.le
  refine ⟨l,⟨hl,hlr⟩,?_,?_⟩
  · intro u hu v hv
    exact (hc' (hq hu (mem_closedBall_self hl.le)) (hq hv (mem_closedBall_self hl.le))).1
  intro u hu v hv
  exact (hc' (hq (mem_closedBall_self hl.le) hu) (hq (mem_closedBall_self hl.le) hv)).2

/-- Projected first label. -/
def first_label {s : ℝ} (hs : 0 < s) (hx : closedBall p.1 s ⊆ ball p.1 r)
    (hf : InjOn f (closedBall p.1 s)) : LabelChange U V := by
  exact
    ⟨closedBall p.1 s,f,fun x => stableChange U V T p x p.2,isCompact_closedBall _ _,
      convex_iff_ordConnected.mp (convex_closedBall _ _),⟨_,mem_closedBall_self hs.le⟩,
      hx.trans H.left,
      fun _ h => (H.flight.regular (hx h) (mem_ball_self H.pos)).1.continuousAt.continuousWithinAt,
      hf,H.first.mono_left hx,H.changes.2.comp («f» := fun x => (x,p.2))
        (continuousOn_id.prodMk continuousOn_const)
        (fun _ h => ⟨hx h,mem_ball_self H.pos⟩)⟩

/-- Projected second label. -/
def second_label {s : ℝ} (hs : 0 < s) (hy : closedBall p.2 s ⊆ ball p.2 r)
    (hg : InjOn g (closedBall p.2 s)) : LabelChange U V := by
  exact
    ⟨closedBall p.2 s,g,unstableChange U V T p p.1,isCompact_closedBall _ _,
      convex_iff_ordConnected.mp (convex_closedBall _ _),⟨_,mem_closedBall_self hs.le⟩,
      hy.trans H.right,
      fun _ h => (H.flight.regular (mem_ball_self H.pos) (hy h)).2.continuousAt.continuousWithinAt,
      hg,H.second.mono_left hy,H.changes.1.comp («f» := fun y => (p.1,y))
        (continuousOn_const.prodMk continuousOn_id)
        (fun _ h => ⟨mem_ball_self H.pos,hy h⟩)⟩

/-- Overlap from a fixed-time projection.
Use compact subintervals about both central labels. -/
theorem rectangle :
    ∃ B : BoxOverlap U V, p.1 ∈ interior B.X.I ∧ p.2 ∈ interior B.Y.I ∧
      B.X.f = f ∧ B.Y.f = g ∧ B.X.I ⊆ ball p.1 r ∧ B.Y.I ⊆ ball p.2 r := by
  obtain ⟨s,hs,hf,hg⟩ := H.smaller
  have hx : closedBall p.1 s ⊆ ball p.1 r := closedBall_subset_ball hs.2
  have hy : closedBall p.2 s ⊆ ball p.2 r := closedBall_subset_ball hs.2
  let X := H.first_label hs.1 hx hf
  let Y := H.second_label hs.1 hy hg
  exact ⟨⟨X,Y,fun _ h _ k => H.origin (hx h) (hy k),fun _ h _ k => H.circuit (hx h) (hy k)⟩,
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hs.1),
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hs.1),rfl,rfl,hx,hy⟩

end LabelProjection
end Flows.Anosov.Scales

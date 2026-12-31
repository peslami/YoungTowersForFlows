module

public import Flows.Anosov.Geometry.HeightsWindow

/-! # Finite cover by boxes with uniform height estimates -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Flow.Heights.Window
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} (W : Window A) {z : ℝ × ℝ}

/-- Closed rectangle in the larger disk.
Use the coordinate radius bounds. -/
theorem closed (hz : z ∈ closure (ball (0:ℝ) W.r) ×ˢ closure (ball (0:ℝ) W.r)) :
    z ∈ closedBall 0 (2*W.r) := by
  have h : W.r ≤ 2*W.r := by linarith [W.pos]
  rw [mem_closedBall,Prod.dist_eq]
  exact (max_le (mem_closedBall.mp (closure_ball_subset_closedBall hz.1))
    (mem_closedBall.mp (closure_ball_subset_closedBall hz.2))).trans h

/-- Disk inside the target.
Use the larger closed coordinate ball. -/
theorem disk_target (hz : z ∈ closure (ball (0:ℝ) W.r) ×ˢ closure (ball (0:ℝ) W.r)) :
    (z,(0:ℝ)) ∈ W.b.target := by
  apply W.outer
  rw [mem_closedBall,Prod.dist_eq]
  exact max_le (W.closed hz) (by change dist (0:ℝ) 0 ≤ _; rw [dist_self]; linarith [W.pos])

/-- Heights relative to the center.
Choose the central point as the start of both routes. -/
def heights : Heights A W.b where
  adapted := W.adapted
  I := ball 0 W.r
  J := ball 0 W.r
  first := convex_iff_ordConnected.mp (convex_ball _ _)
  second := convex_iff_ordConnected.mp (convex_ball _ _)
  target := fun _ h => W.disk_target ⟨subset_closure h.1,subset_closure h.2⟩
  a := 0
  d := 0
  h := 0
  ha := mem_ball_self W.pos
  hd := mem_ball_self W.pos
  start := W.outer (mem_closedBall_self (by linarith [W.pos]))

/-- Admissibility throughout the rectangle.
Apply the two route condition of the nested box. -/
theorem accessible (hz : z ∈ W.heights.I ×ˢ W.heights.J) :
    W.heights.accessible z.1 z.2 :=
  W.sides z (W.closed ⟨subset_closure hz.1,subset_closure hz.2⟩)

/-- For Lemma 11.5. Finite atlas with uniform estimates.
Cover the compact manifold by smaller boxes and use the common Hölder estimate. -/
theorem atlas (A : Flow M) :
    ∃ s : Finset (Window A), (∀ p : M, ∃ W ∈ s, p ∈ W.core) ∧
      ∃ α K : ℝ, 0 < α ∧ 0 < K ∧ ∀ W ∈ s,
        (∀ z ∈ W.heights.I ×ˢ W.heights.J, W.heights.accessible z.1 z.2) ∧
        ∀ u ∈ W.heights.I ×ˢ W.heights.J, ∀ v ∈ W.heights.I ×ˢ W.heights.J,
          |W.heights.D u.1 u.2 - W.heights.D v.1 v.2| ≤ K * dist u v ^ α := by
  let := A.compact
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun W : Window A => W.core)
    (fun W => W.open_core) (fun p _ => by
      obtain ⟨W,hp,_⟩ := around A p
      exact mem_iUnion.mpr ⟨W,hp⟩)
  obtain ⟨α,K,ha,hK,h⟩ := uniform A (b := fun W : s => W.val.b) (fun W => W.val.heights)
    (fun W _ hz => W.val.disk_target hz)
  refine ⟨s,?_,α,K,ha,hK,?_⟩
  · intro p
    obtain ⟨W,hW,hp⟩ := mem_iUnion₂.mp (hs (mem_univ p))
    exact ⟨W,hW,hp⟩
  intro W hW
  exact ⟨fun _ hz => W.accessible hz,h ⟨W,hW⟩⟩

end Flows.Anosov.Flow.Heights.Window

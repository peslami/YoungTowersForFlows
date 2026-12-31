import Flows.Billiards3D.Rectangles.SmallData

/-! # SmallBijection -/

open Billiard3D Billiard3D.Table Real Set Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Window
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {x y : E3 × E3} {r K : ℝ}

namespace Data
variable (W : Data T)

/-- Near. -/
theorem near {x y : E3 × E3} (hx : x ∈ W.window) (hy : y ∈ W.window) :
    dist x y ≤ 1/2 := by
  have hx' := mem_ball.mp hx.1
  have hy' := mem_ball.mp hy.1
  rw [dist_comm y W.center] at hy'
  exact (dist_triangle x W.center y).trans (by linarith only [W.small,hx',hy'])

/-- Projected. -/
theorem projected (S : Projection T M) (hx : x ∈ W.window) (hy : y ∈ W.window) :
    dist (S.project x) (S.project y) = dist x y :=
  isometry W.horizon S hx.2 hy.2 (W.near hx hy)

/-- The ball projects bijectively on the local
section. Every local section point has the same canonical lift
for all distance comparisons. -/
theorem bijective (S : Projection T M) :
    BijOn S.project W.window (W.source S ∩ surface S) := by
  refine ⟨fun y hy => ⟨?_,y,hy.2,rfl⟩,?_,fun _ hp => onto W.horizon S W.mem hp⟩
  · have hc : W.center ∈ W.window := ⟨mem_ball_self W.pos,W.mem⟩
    exact mem_ball.mpr ((W.projected S hy hc).trans_lt (mem_ball.mp hy.1))
  intro a ha b hb h
  apply dist_eq_zero.mp
  rw [← W.projected S ha hb,h,dist_self]

/-- The coordinate map first takes the local
lift and then projects the two collision vectors. -/
def localCoord (S : Projection T M) (p : M) :=
  W.back (Function.invFunOn S.project W.window p)

/-- Compute. -/
theorem compute (S : Projection T M) (hx : x ∈ W.window) :
    W.localCoord S (S.project x) = W.back x := by
  obtain ⟨hy,he⟩ := Function.invFunOn_pos (show S.project x ∈ S.project '' W.window
    from ⟨x,hx,rfl⟩)
  exact congrArg W.back ((W.bijective S).injOn hy hx he)

end Data

end Flows.Billiards3D.Section.Window

module

public import Flows.Anosov.RelativeMotion.RelativeSignOverlap
public import Flows.Anosov.Scales.ScalesProjectionTime

/-! # Reading a transition at a common point -/

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {V : Volume M} {b c : Flow.Chart M} {p : M} {z : Coordinates}
    {U W : Passage.Box A} {T r : ℝ} {u : ℝ × ℝ}

/-- Shift of origin.
Move the initial height by the projection time. -/
theorem read_shift (h : Projects U W T u r) (hz : z ∈ U.b.target)
    (hw : (z.1,z.2-T) ∈ ball (u,0) r) :
    (W.b (U.b.symm z)).1 =
      (firstMap A U.b W.b T (u,0) z.1.1,secondMap A U.b W.b T (u,0) z.1.2) := by
  have he : A.act T (U.b.symm (z.1,z.2-T)) = U.b.symm z := by
    rw [U.adapted.2.2.2.1 _ _ (h hw).1,A.add,show T + (z.2-T) = z.2 by ring,
      ← U.adapted.2.2.2.1 z.1 z.2 hz]
  have hh := h.read hw
  simp only [flight,Function.comp_apply,he] at hh
  exact hh

/-- Orientation at the common point.
Use the projected coordinate derivatives in the overlap formula. -/
theorem read_orientation (V : Volume M) (hp : p ∈ U.b.source) (hq : p ∈ W.b.source)
    (h : Projects U W (U.b p).2 (U.b p).1 r) (hr : 0 < r) :
    let f := firstMap A U.b W.b (U.b p).2 ((U.b p).1,0)
    let g := secondMap A U.b W.b (U.b p).2 ((U.b p).1,0)
    oriented V U.b (U.b p) = (deriv f (U.b p).1.1 * deriv g (U.b p).1.2) *
      oriented V W.b (W.b p) := by
  obtain ⟨hf,hg⟩ := h.regular (mem_ball_self hr) (mem_ball_self hr)
  refine oriented_change V U.adapted hp W.adapted hq (hf.differentiableAt one_ne_zero)
    (hg.differentiableAt one_ne_zero) ?_
  have hc : Continuous (fun w : Coordinates => (w.1,w.2 - (U.b p).2)) := by fun_prop
  have hu : ((U.b p).1,(U.b p).2 - (U.b p).2) ∈ ball ((U.b p).1,0) r := by
    rw [sub_self]
    exact mem_ball_self hr
  filter_upwards [U.b.open_target.mem_nhds (U.b.map_source hp),
    hc.continuousAt (isOpen_ball.mem_nhds hu)] with z hz hw using read_shift h hz hw

end Flows.Anosov.Relative

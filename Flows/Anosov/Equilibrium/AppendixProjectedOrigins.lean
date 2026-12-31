module

public import Flows.Anosov.Equilibrium.AppendixProjectedHeights

/-! # Continuous changes of the two strong origins -/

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

/-- Transport of the unstable origin.
The projection time and the terminal height contribute with opposite signs. -/
theorem origin (hx : x ∈ ball p.1 r) (hy : y ∈ ball p.2 r) :
    A.act (-unstableChange U V T p p.1 y) ((outer_origin U).oU x y) =
      (outer_origin V).oU (f x) (g y) := by
  have ht := at_zero (p := p) hx hy
  let d := A.act T (disk U.b (x,y))
  have hd : d ∈ V.b.source := (H.flight ht).2
  have he : d = A.act (projected_height U V T x y) (disk V.b (f x,g y)) := by
    have hl : (V.b d).1 = (f x,g y) := H.flight.read ht
    rw [← hl]
    exact (V.b.left_inv hd).symm.trans (V.adapted.2.2.2.1 _ _ (V.b.map_source hd))
  rw [← H.fixed_horizontal hx (mem_ball_self H.pos) hy]
  unfold unstableChange Heights.oU
  rw [A.add,show -((outer_origin U).u x y + projected_height U V T x y - T -
      (outer_origin V).u (f x) (g y)) + (outer_origin U).u x y =
      ((outer_origin V).u (f x) (g y) - projected_height U V T x y) + T by ring,← A.add]
  unfold d at he
  rw [he,A.add,sub_add_cancel]

/-- Relation between the two changes.
Use the signed circuit times in the two reference charts. -/
theorem circuit (hx : x ∈ ball p.1 r) (hy : y ∈ ball p.2 r) :
    stableChange U V T p x p.2 = -(outer_origin U).D x y +
      -unstableChange U V T p p.1 y - (-(outer_origin V).D (f x) (g y)) := by
  rw [H.fixed_vertical hx (mem_ball_self H.pos) hy,← H.fixed_horizontal hx (mem_ball_self H.pos) hy]
  unfold stableChange unstableChange Heights.s Heights.u Heights.D
  rw [Circulation.Form.difference,Circulation.Form.difference]
  ring

/-- Continuity in the projected labels.
Both height changes are continuous throughout the open rectangle. -/
theorem changes :
    ContinuousOn (uncurry (unstableChange U V T p)) (ball p.1 r ×ˢ ball p.2 r) ∧
    ContinuousOn (uncurry (stableChange U V T p)) (ball p.1 r ×ˢ ball p.2 r) := by
  let I := ball p.1 r ×ˢ ball p.2 r
  have hm : MapsTo (Prod.map f g) I (Relative.labels V ×ˢ Relative.labels V) :=
    fun _ h => ⟨H.first h.1,H.second h.2⟩
  have hc : ContinuousOn (Prod.map f g) I := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := H.flight.regular hz.1 hz.2
    exact ((h₁.continuousAt.comp continuousAt_fst).prodMk
      (h₂.continuousAt.comp continuousAt_snd)).continuousWithinAt
  have ht : ContinuousOn (uncurry (projected_height U V T)) I := by
    intro z hz
    have hh := flight_regular (U := U) (W := V) (H.flight (at_zero (p := p) hz.1 hz.2))
    exact (hh.continuousAt.comp («f» := fun z : ℝ × ℝ => (z,(0:ℝ)))
      (continuousAt_id.prodMk continuousAt_const)).snd.continuousWithinAt
  have h (W : Passage.Box A) :
      ContinuousOn (uncurry (outer_origin W).u) (Relative.labels W ×ˢ Relative.labels W) ∧
      ContinuousOn (uncurry (outer_origin W).s) (Relative.labels W ×ˢ Relative.labels W) := by
    have hd := Records.continuous_D (outer_origin W)
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    refine ⟨LeafDistance.height_continuous W,((LeafDistance.height_continuous W).add hd).congr ?_⟩
    intro z _
    exact Circulation.Form.difference _ _ _ _ _ _
  have hi : I ⊆ Relative.labels U ×ˢ Relative.labels U := prod_mono H.left H.right
  exact ⟨((((h U).1.mono hi).add ht).sub continuousOn_const).sub ((h V).1.comp hc hm),
    ((((h V).2.comp hc hm).add continuousOn_const).sub ht).sub ((h U).2.mono hi)⟩

end LabelProjection
end Flows.Anosov.Scales

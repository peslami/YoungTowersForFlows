module

public import Flows.Anosov.Equilibrium.AppendixRealize
public import Flows.Anosov.Pressure.PlaqueCenterFormula

/-! # Strong stable arcs at every unstable label -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flows.Anosov.Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U : Passage.Box A} {a t x y j : ℝ}

/-- Stable origins by time reversal.
The reversed horizontal and vertical integrals are the negatives of their
counterparts in the original chart. -/
theorem reverse_stable (hx : x ∈ labels U) (hy : y ∈ labels U) :
    (outer_origin (exchange U)).oU y x = (outer_origin U).oS x y := by
  have hz : (0:ℝ) ∈ labels U := mem_closedBall_self (by linarith [U.pos])
  change A.act (-((A.backward.coefficients (reverseBox U.b)).unstableOrigin 0 0 0 y x))
    (disk (reverseBox U.b) (y,x)) =
    A.act ((A.coefficients U.b).stableOrigin 0 0 0 x y) (disk U.b (x,y))
  rw [reverse_disk]
  simp only [Circulation.Form.unstableOrigin,Circulation.Form.stableOrigin,
    swapped_horizontal (reverse_disk U.b) hx hz hy,swapped_vertical (reverse_disk U.b) hz hx hz]
  congr 1
  ring

/-- Time on the transverse weak stable plaque.
At the first label j the stable origin has the additional circuit time. -/
def plaqueTime (U : Passage.Box A) (j t y : ℝ) := t + (outer_origin U).D j y

/-- Transverse point.
This identifies the time translate of the strong stable arc with the point
of the horizontal strong unstable arc at the fixed first label. -/
theorem stable_point (U : Passage.Box A) (j t y : ℝ) :
    A.act t ((outer_origin U).oS j y) =
      A.act (plaqueTime U j t y) ((outer_origin U).oU j y) := by
  unfold Heights.oS Heights.oU Heights.s Heights.u plaqueTime Heights.D
  rw [A.add,A.add,Circulation.Form.difference]
  congr 1
  ring

/-- Complete lift on a transverse strong stable arc. -/
theorem transverse_lift (hj : j ∈ labels U)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ z, A.backward.un (-t) z ≤ exp (-a*t)) (t : ℝ) :
    Nonempty (A.backward.LiftedArc a (labels U)
      (fun y => A.act t ((outer_origin U).oS j y))) := by
  obtain ⟨D,p,hD,hp,hi,he⟩ := shifted_line (U := exchange U) (y := j) hj hs (-t)
  refine ⟨D,p,hD,hp,hi,?_⟩
  intro y hy
  rw [he y hy,backward_act,neg_neg,reverse_stable hj hy]

/-- Continuity of the variable time. -/
theorem plaqueTime_continuous (hj : j ∈ labels U) (t : ℝ) :
    ContinuousOn (plaqueTime U j t) (labels U) := by
  have hd := Records.continuous_D (outer_origin U)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  exact continuousOn_const.add (hd.comp (f := fun y => (j,y))
    (continuousOn_const.prodMk continuousOn_id) (fun _ hy => ⟨hj,hy⟩))

/-- Uniform tracking of the new transversal.
For fixed time the additional circuit displacement is bounded by four. -/
theorem transverse_tracking (hj : j ∈ labels U)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ z, A.un (-t) z ≤ exp (-a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ z, A.backward.un (-t) z ≤ exp (-a*t)) (t : ℝ) :
    let R := outer_origin U
    ∃ L ≥ 0, ∀ y ∈ labels U, A.backward.Tracks (R.oU 0 y)
      (A.act t (R.oS j y)) (-plaqueTime U j t y) a L := by
  intro R
  obtain ⟨r,hr,h⟩ := adapted_tracking U hu hs
  obtain ⟨L,hL,k⟩ := overlap_tracking A.backward a hr.le (le_refl 0) (|t|+4)
  refine ⟨L,hL,?_⟩
  intro y hy
  have he : A.backward.act (-plaqueTime U j t y) (R.oU j y) = A.act t (R.oS j y) := by
    rw [backward_act,neg_neg,stable_point]
  have hv := A.backward.tracks_act (A.act t (R.oS j y)) 0 a
  rw [A.backward.zero] at hv
  have hw : |-plaqueTime U j t y| ≤ |t|+4 := by
    rw [abs_neg]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (outer_times hj hy).2)
  simpa only [zero_add,sub_zero] using
    k _ _ _ _ _ _ _ (h _ hj _ hy).2 hv he (by rw [abs_zero]; positivity) hw

end Flows.Anosov.Equilibrium

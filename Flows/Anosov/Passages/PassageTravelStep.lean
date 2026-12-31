module

public import Flows.Anosov.Passages.PassageTravel
public import Flows.Anosov.Passages.PassageItinerary

/-! # Travel time on a unit step -/

@[expose] public section
open Set Metric Manifold
noncomputable section
namespace Flows.Anosov.Passage
open Flow Flow.Adapted
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b c : Chart M} {n i : ℕ} {u v z : Coordinates} {T : ℝ}

/-- Vertical derivative of the unit step.
Use the generator in the two adapted charts. -/
theorem unit_time (hb : A.Adapted b) (hc : A.Adapted c) (hz : z ∈ domain A b c T) :
    fderiv ℝ (flight A b c T) z (0,1) = (0,1) := by
  have hq : A.act T (b.symm z) ∈ c.source := hz.2
  have hs := (A.spatial T).mdifferentiable (by decide) (b.symm z)
  have ht := (hc.forward hq).comp (b.symm z) hs
  have hh := mfderiv_comp_apply z ht (hb.back hz.1) (0,1)
  rw [mfderiv_comp_apply _ (hc.forward hq) hs,mfderiv_eq_fderiv,
    hb.vertical (u := z.1) (t := z.2) hz.1,A.generator_invariant] at hh
  exact hh.trans (generator hc hq)

/-- Invariance of height change.
Integrate the vertical derivative along a segment of fixed labels. -/
theorem height_change (hb : A.Adapted b) (hc : A.Adapted c)
    {D : Set Coordinates} (hs : Convex ℝ D) (hd : D ⊆ domain A b c T)
    (hu : u ∈ D) (hv : v ∈ D) (he : u.1 = v.1) :
    u.2 - (flight A b c T u).2 = v.2 - (flight A b c T v).2 := by
  apply segment_constant (F := fun z => z.2 - (flight A b c T z).2) hs hu hv
  intro z hz
  have hf := (hasFDerivAt_id (𝕜 := ℝ) z).snd.sub
    (flight_diff hb hc (hd hz)).hasFDerivAt.snd
  refine ⟨hf.differentiableAt,?_⟩
  erw [hf.fderiv]
  change (v-u).2 - (fderiv ℝ (flight A b c T) z (v-u)).2 = 0
  rw [show v-u = (v.2-u.2) • ((0,1):Coordinates) by ext <;> simp [he],
    map_smul,unit_time hb hc (hd hz),sub_self]

section
open Itinerary
variable (S : Itinerary A n)

/-- Flight time of a step.
Choose the height of the center of the step ball. -/
def Itinerary.a (i : ℕ) := travel A (S.W i).b (S.W (i+1)).b (1+(S.center i).2)

/-- Alternative initial heights.
Use constancy of the vertical correction within the ball. -/
theorem Itinerary.time_eq (hi : i < n) (hz : z ∈ ball (S.center i) (S.radius i)) :
    S.a i z.1 = 1+z.2 - (flight A (S.W i).b (S.W (i+1)).b 1 z).2 := by
  let w := (z.1,(S.center i).2)
  have hw : w ∈ ball (S.center i) (S.radius i) := by
    have hh := mem_ball.mp hz
    rw [Prod.dist_eq] at hh
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (max_lt_iff.mp hh).1 (by simpa [w] using dist_nonneg.trans_lt (mem_ball.mp hz))
  have ht := ((S.W i).adapted.2.2.2.1 _ _ (S.overlap i hi hw).1)
  have he := height_change (S.W i).adapted (S.W (i+1)).adapted
    (convex_ball _ _) (S.overlap i hi) hw hz rfl
  have hf : A.act 1 ((S.W i).b.symm w) =
      A.act (1+(S.center i).2) ((S.W i).b.symm (z.1,0)) := by
    rw [ht,A.add]
  simp only [flight,Function.comp_apply,hf] at he
  exact (add_sub_assoc _ _ _).trans ((congrArg (1+·) he).trans (add_sub_assoc _ _ _).symm)

/-- Motion between disks.
The flight time carries a disk point to the point with the next pair of labels. -/
theorem Itinerary.travel_step (hi : i < n) (hz : z ∈ ball (S.center i) (S.radius i)) :
    A.act (S.a i z.1) (disk (S.W i).b z.1) =
      disk (S.W (i+1)).b (S.f i z.1.1,S.g i z.1.2) := by
  let q := A.act 1 ((S.W i).b.symm z)
  have hq : q ∈ (S.W (i+1)).b.source := (S.overlap i hi hz).2
  have ht : A.act (1+z.2) (disk (S.W i).b z.1) = q := by
    rw [← A.add,disk,← (S.W i).adapted.2.2.2.1 _ _ (S.overlap i hi hz).1]
  have hc : A.act ((S.W (i+1)).b q).2 (disk (S.W (i+1)).b ((S.W (i+1)).b q).1) = q :=
    ((S.W (i+1)).adapted.2.2.2.1 _ _ ((S.W (i+1)).b.map_source hq)).symm.trans
      ((S.W (i+1)).b.left_inv hq)
  rw [S.time_eq hi hz,← S.step hi hz,sub_eq_neg_add,← A.add,ht]
  change A.act (-((S.W (i+1)).b q).2) q = disk (S.W (i+1)).b ((S.W (i+1)).b q).1
  simpa only [A.add,neg_add_cancel,A.zero] using (congrArg (A.act (-((S.W (i+1)).b q).2)) hc).symm

end
end Flows.Anosov.Passage

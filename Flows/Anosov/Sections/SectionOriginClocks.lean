module

public import Flows.Anosov.Sections.SectionContractingRectangle
public import Flows.Anosov.Scales.ScalesProjectionTime

/-! # Shifted clocks and fixed-time projections -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}

open Passage Scales
variable {U : Box A} {J : Set ℝ} {x y u w t s r : ℝ}

/-- Read a shifted visit in a fixed-time projection.
The final height is the reference time minus the visiting time. -/
theorem read_visit (h : Projects U U t (x,y) r) {a v : ℝ}
    (ha : a ∈ ball x r) (hv : v ∈ ball y r)
    (he : A.act s (disk U.b (a,v)) = disk U.b (u,w))
    (hz : ((u,w),t-s) ∈ U.b.target) :
    firstMap A U.b U.b t ((x,y),0) a = u ∧
    secondMap A U.b U.b t ((x,y),0) v = w ∧
    projected_height U U t a v = t-s := by
  have hm : ((a,v),(0:ℝ)) ∈ ball ((x,y),(0:ℝ)) r := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq,dist_self]
    exact max_lt (max_lt ha hv) (dist_nonneg.trans_lt (mem_ball.mp ha))
  have ht : flight A U.b U.b t ((a,v),0) = ((u,w),t-s) := by
    have hi : A.act t (disk U.b (a,v)) = U.b.symm ((u,w),t-s) := by
      rw [U.adapted.2.2.2.1 _ _ hz]
      change _ = A.act (t-s) (disk U.b (u,w))
      rw [← he,A.add,sub_add_cancel]
    change U.b (A.act t (disk U.b (a,v))) = _
    rw [hi,U.b.right_inv hz]
  have hk := h.read hm
  rw [ht] at hk
  exact ⟨congrArg Prod.fst hk.symm,congrArg Prod.snd hk.symm,congrArg Prod.snd ht⟩

/-- Open domain at each visit.
There is no common lower bound imposed on the projection radius. -/
theorem visit_domain (hx : ((x,y),(0:ℝ)) ∈ U.b.target)
    (hw : ((u,w),(0:ℝ)) ∈ U.b.target)
    (ht : A.act t (disk U.b (x,y)) = disk U.b (u,w)) :
    ∃ r > 0, Projects U U t (x,y) r := by
  have hd : ((x,y),(0:ℝ)) ∈ domain A U.b U.b t := by
    refine ⟨hx,?_⟩
    change A.act t (disk U.b (x,y)) ∈ U.b.source
    rw [ht]
    exact U.b.map_target hw
  exact Metric.mem_nhds_iff.mp ((open_domain A U.b U.b t).mem_nhds hd)

/-- Constancy of time between strong stable origins.
A continuous family of actual visits suffices. The two reference
labels need not lie in the interior. -/
theorem stable_clock (R : Heights A U.b) (hx : x ∈ R.I) (hu : u ∈ R.I)
    {τ Y : ℝ → ℝ} (ht : ContinuousOn τ R.J) (hk : ContinuousOn Y R.J)
    (hm : MapsTo Y R.J R.J)
    (he : ∀ v ∈ R.J, A.act (τ v) (disk U.b (x,v)) = disk U.b (u,Y v)) :
    ∀ v ∈ R.J, ∀ z ∈ R.J, τ v + R.s u (Y v) - R.s x v =
      τ z + R.s u (Y z) - R.s x z := by
  let f := fun z => τ z + R.s u (Y z) - R.s x z
  have hj : IsPreconnected R.J := (convex_iff_ordConnected.mpr R.second).isPreconnected
  intro v hv z hz
  refine hj.induction₂ (fun a c => f a = f c) ?_
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hv hz
  intro a ha
  have h₁ := R.target (x,a) ⟨hx,ha⟩
  have h₂ := R.target (u,Y a) ⟨hu,hm ha⟩
  obtain ⟨d,hd,h⟩ := visit_domain (U := U) h₁ h₂ (he a ha)
  have h₃ : ContinuousWithinAt (fun i => ((u,Y i),τ a - τ i)) R.J a :=
    (continuousWithinAt_const.prodMk (hk a ha)).prodMk
      (continuousWithinAt_const.sub (ht a ha))
  have h₄ : ((u,Y a),τ a - τ a) ∈ U.b.target := by rwa [sub_self]
  have hx' : x ∈ ball x d := mem_ball_self hd
  have ha' : a ∈ ball a d := mem_ball_self hd
  obtain ⟨hfx,hga,hsa⟩ := read_visit h hx' ha' (he a ha) h₄
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hd),
    h₃ (U.b.open_target.mem_nhds h₄)] with i hi hi' hi''
  obtain ⟨_,hgi,hsi⟩ := read_visit h hx' hi' (he i hi) hi''
  have hq := h.vertical hx' ha' hi'
  rw [hfx,hga,hgi,hsa,hsi] at hq
  have hs (l : ℝ) (hl : l ∈ R.I) {j k : ℝ} (hj : j ∈ R.J) (hk : k ∈ R.J) :
      R.s l k - R.s l j = -(∫ t in j..k, (A.coefficients U.b).Q l t) :=
    R.regular.stable R.hd hl hj hk
  unfold f
  linarith only [hq,hs x hx ha hi,hs u hu (hm ha) (hm hi)]

/-- Constancy of time between strong unstable origins.
A continuous family of actual visits suffices. The two reference
labels need not lie in the interior. -/
theorem unstable_clock (R : Heights A U.b) (hx : x ∈ R.J) (hu : u ∈ R.J)
    {τ Y : ℝ → ℝ} (ht : ContinuousOn τ R.I) (hk : ContinuousOn Y R.I)
    (hm : MapsTo Y R.I R.I)
    (he : ∀ v ∈ R.I, A.act (τ v) (disk U.b (v,x)) = disk U.b (Y v,u)) :
    ∀ v ∈ R.I, ∀ z ∈ R.I, τ v + R.u (Y v) u - R.u v x =
      τ z + R.u (Y z) u - R.u z x := by
  let f := fun z => τ z + R.u (Y z) u - R.u z x
  have hj : IsPreconnected R.I := (convex_iff_ordConnected.mpr R.first).isPreconnected
  intro v hv z hz
  refine hj.induction₂ (fun a c => f a = f c) ?_
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hv hz
  intro a ha
  have h₁ := R.target (a,x) ⟨ha,hx⟩
  have h₂ := R.target (Y a,u) ⟨hm ha,hu⟩
  obtain ⟨d,hd,h⟩ := visit_domain (U := U) h₁ h₂ (he a ha)
  have h₃ : ContinuousWithinAt (fun i => ((Y i,u),τ a - τ i)) R.I a :=
    ((hk a ha).prodMk continuousWithinAt_const).prodMk
      (continuousWithinAt_const.sub (ht a ha))
  have h₄ : ((Y a,u),τ a - τ a) ∈ U.b.target := by rwa [sub_self]
  have hx' : x ∈ ball x d := mem_ball_self hd
  have ha' : a ∈ ball a d := mem_ball_self hd
  obtain ⟨hga,hfx,hsa⟩ := read_visit h ha' hx' (he a ha) h₄
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hd),
    h₃ (U.b.open_target.mem_nhds h₄)] with i hi hi' hi''
  obtain ⟨hgi,_,hsi⟩ := read_visit h hi' hx' (he i hi) hi''
  have hq := h.horizontal ha' hi' hx'
  rw [hfx,hga,hgi,hsa,hsi] at hq
  have hs (l : ℝ) (hl : l ∈ R.J) {j k : ℝ} (hj : j ∈ R.I) (hk : k ∈ R.I) :
      R.u k l - R.u j l = -(∫ t in j..k, (A.coefficients U.b).P t l) :=
    R.regular.unstable R.ha hj hk hl
  unfold f
  linarith only [hq,hs x hx ha hi,hs u hu (hm ha) (hm hi)]

/-- The elapsed times from strong origin to strong origin. -/
def Heights.stableTime (R : Heights A b) (x y u w t : ℝ) := t + R.s u w - R.s x y
def Heights.unstableTime (R : Heights A b) (x y u w t : ℝ) := t + R.u u w - R.u x y

/-- The two elapsed times at a disk visit and their difference. -/
theorem Heights.elapsed (R : Heights A b)
    (he : A.act t (disk b (x,y)) = disk b (u,w)) :
    A.act (R.stableTime x y u w t) (R.oS x y) = R.oS u w ∧
    A.act (R.unstableTime x y u w t) (R.oU x y) = R.oU u w ∧
    R.stableTime x y u w t = R.unstableTime x y u w t + R.D u w - R.D x y := by
  unfold oS oU stableTime unstableTime
  rw [A.add,A.add,sub_add_cancel,sub_add_cancel,add_comm t,add_comm t,← A.add,← A.add,he]
  refine ⟨rfl,rfl,?_⟩
  unfold Heights.s Heights.u Heights.D
  rw [Circulation.Form.difference,Circulation.Form.difference]
  ring


variable {ε : ℝ}

/-- On a whole stable plaque the first disk returns
give a single elapsed time between stable origins. -/
theorem TwoSided.stable_time (R : Heights A U.b) (h : A.TwoSided U.b R.I R.J ε)
    (hx : x ∈ R.I) (hy : y ∈ R.J) (hu : u ∈ R.I) (hw : w ∈ R.J)
    (ht : A.FirstPositive (disk U.b '' (R.I ×ˢ R.J)) (disk U.b (x,y)) t)
    (he : A.act t (disk U.b (x,y)) = disk U.b (u,w)) :
    ∀ v ∈ R.J, ∃ z ∈ interior R.J, ∃ s : ℝ,
      A.FirstPositive (disk U.b '' (R.I ×ˢ R.J)) (disk U.b (x,v)) s ∧
      A.act s (disk U.b (x,v)) = disk U.b (u,z) ∧
      R.stableTime x v u z s = R.stableTime x y u w t := by
  obtain ⟨τ,Y,k,hk⟩ := h.forward x hx y hy u hu w hw t ht he
  intro v hv
  refine ⟨Y v,(hk v hv).1,τ v,(hk v hv).2,k.arrival v hv,?_⟩
  have hh := stable_clock R hx hu k.time k.label
    (fun i hi => interior_subset (hk i hi).1) k.arrival v hv y hy
  rw [k.reference.1,k.reference.2] at hh
  exact hh

/-- On a whole unstable plaque the preceding disk returns
give a single positive-direction elapsed time between unstable origins. -/
theorem TwoSided.unstable_time (R : Heights A U.b) (h : A.TwoSided U.b R.I R.J ε)
    (hx : x ∈ R.I) (hy : y ∈ R.J) (hu : u ∈ R.I) (hw : w ∈ R.J)
    (ht : A.FirstPositive (disk U.b '' (R.I ×ˢ R.J)) (disk U.b (x,y)) t)
    (he : A.act t (disk U.b (x,y)) = disk U.b (u,w)) :
    ∀ z ∈ R.I, ∃ v ∈ interior R.I, ∃ s : ℝ,
      A.FirstPositive (disk U.b '' (R.I ×ˢ R.J)) (disk U.b (v,y)) s ∧
      A.act s (disk U.b (v,y)) = disk U.b (z,w) ∧
      R.unstableTime v y z w s = R.unstableTime x y u w t := by
  have hm {a c : ℝ} (ha : a ∈ R.I) (hc : c ∈ R.J) :
      disk U.b (a,c) ∈ disk U.b '' (R.I ×ˢ R.J) :=
    mem_image_of_mem _ (show (a,c) ∈ R.I ×ˢ R.J from ⟨ha,hc⟩)
  have h₂ := (first_reverse (hm hx hy) (hm hu hw) he).mp ht
  have h₃ : A.backward.act t (disk U.b (u,w)) = disk U.b (x,y) := by
    rw [backward_act,← he,A.add,neg_add_cancel,A.zero]
  have hr := h.reverse w hw u hu y hy x hx t
  rw [reverse_section,reverse_disk,reverse_disk] at hr
  obtain ⟨τ,B,k,hk⟩ := hr h₂ h₃
  have hf (z : ℝ) (hz : z ∈ R.I) :
      A.act (-(τ z)) (disk U.b (z,w)) = disk U.b (B z,y) := by
    have hf := k.arrival z hz
    rw [reverse_disk,reverse_disk,backward_act] at hf
    exact hf
  intro z hz
  obtain ⟨hi,hp⟩ := hk z hz
  rw [reverse_disk] at hp
  have he' : A.act (τ z) (disk U.b (B z,y)) = disk U.b (z,w) := by
    rw [← hf z hz,A.add,add_neg_cancel,A.zero]
  refine ⟨B z,hi,τ z,(first_reverse (hm (interior_subset hi) hy) (hm hz hw) he').mpr hp,he',?_⟩
  have hh := unstable_clock R hw hy k.time.neg k.label
    (fun i hi => interior_subset (hk i hi).1) hf z hz u hu
  simp only [Pi.neg_apply,k.reference.1,k.reference.2] at hh
  unfold Heights.unstableTime
  linarith only [hh]


end Flows.Anosov.Flow

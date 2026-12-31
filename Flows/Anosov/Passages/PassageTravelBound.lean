module

public import Flows.Anosov.Passages.PassageTravelStep
public import Flows.Anosov.Passages.PassageDisk
public import Flows.Anosov.Passages.PassageCover

/-! # Bounds on the mixed derivative of flight time -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Charts Mixed
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {η C D r s : ℝ} {p : M} {w : ℝ × ℝ} {f : ℝ × ℝ → ℝ}

/-- Mixed derivative control on a ball.
Require equality of both derivatives and uniform size and Hölder bounds. -/
def MixedBound (η C : ℝ) (f : ℝ × ℝ → ℝ) (w : ℝ × ℝ) (r : ℝ) :=
  ∃ k : ℝ × ℝ → ℝ, ∀ y ∈ ball w r,
    HasDerivAt (fun t => dy f (t,y.2)) (k y) y.1 ∧
    HasDerivAt (fun t => dx f (y.1,t)) (k y) y.2 ∧
    |k y| ≤ C ∧ ∀ z ∈ ball w r, |k y-k z| ≤ C * ‖y-z‖^η

/-- Restriction of bounds.
Reduce the radius and enlarge the constant. -/
theorem MixedBound.mono (h : MixedBound η C f w r) (hC : C ≤ D) (hr : s ≤ r) :
    MixedBound η D f w s := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  intro y hy
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hk y (ball_subset_ball hr hy)
  exact ⟨h₁,h₂,h₃.trans hC,fun z hz => (h₄ z (ball_subset_ball hr hz)).trans
    (mul_le_mul_of_nonneg_right hC (by positivity))⟩

/-- Choice of local bounds.
Restrict the local Hölder estimate to one ball and bound the common derivative there. -/
theorem MixedBound.near {k : ℝ × ℝ → ℝ} (h : Both f k w) (hl : Local η k w) :
    ∃ r > 0, ∃ C ≥ 0, MixedBound η C f w r := by
  obtain ⟨K,hK,hk⟩ := hl.bound
  obtain ⟨_,H,hH,hh⟩ := hl
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (h.and hk)
  obtain ⟨s,hs,hv⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨min r s,lt_min hr hs,max K H,hK.trans (le_max_left _ _),k,?_⟩
  intro y hy
  obtain ⟨h₁,h₂⟩ := hu (ball_subset_ball (min_le_left _ _) hy)
  refine ⟨h₁.1,h₁.2,h₂.trans (le_max_left _ _),?_⟩
  intro z hz
  have hw : (y,z) ∈ ball (w,w) s := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt ((mem_ball.mp hy).trans_le (min_le_right _ _))
      ((mem_ball.mp hz).trans_le (min_le_right _ _))
  exact (hv hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

section
open Box
variable (U V : Box A)

/-- Inclusion of the inner box.
Use the larger radius of the outer box. -/
theorem Box.inner_outer : U.inner ⊆ U.outerBox :=
  fun _ h => ⟨h.1,closedBall_subset_closedBall (by linarith [U.pos] : U.r ≤ 2*U.r) h.2⟩

/-- Local control on closed overlaps.
Apply the disk regularity result at each point of a larger overlap. -/
theorem Box.time_outer (hU : ∀ q ∈ U.outerBox, DiskAt A η U.b q)
    (hV : ∀ q ∈ V.outerBox, DiskAt A η V.b q)
    (hu : RegularLine A A.unstable A.stable η) (hs : RegularLine A A.stable A.unstable η)
    (he : 0 < η) (he' : η ≤ 1) (hp : p ∈ U.outerBox) (hq : A.act 1 p ∈ V.outerBox) :
    ∃ r > 0, ∃ C ≥ 0, MixedBound η C (travel A U.b V.b (1+(U.b p).2)) (U.b p).1 r := by
  obtain ⟨hz,hb,_⟩ := U.project hp
  have hd : ((U.b p).1,(0:ℝ)) ∈ closedBall 0 (2*U.r) := by
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le (U.in_disk hp).1 (by simp [U.pos.le])
  have hm : U.base p ∈ U.outerBox :=
    ⟨U.b.map_target (U.outer hd),show U.b (U.base p) ∈ _ by rw [hz]; exact hd⟩
  have hf : DiskAt A η V.b (A.act (1+(U.b p).2) (U.base p)) := by
    rw [hb,A.add,add_neg_cancel_right]
    exact hV _ hq
  obtain ⟨_,hk,hl⟩ := travel_local U.adapted hm.1 hz (hU _ hm) hf hu hs he he'
  exact MixedBound.near hk hl

/-- Local control at an inner overlap.
Use inclusion in the larger closed boxes. -/
theorem Box.time_ball (hU : ∀ q ∈ U.outerBox, DiskAt A η U.b q)
    (hV : ∀ q ∈ V.outerBox, DiskAt A η V.b q)
    (hu : RegularLine A A.unstable A.stable η) (hs : RegularLine A A.stable A.unstable η)
    (he : 0 < η) (he' : η ≤ 1) (hp : p ∈ U.inner) (hq : A.act 1 p ∈ V.inner) :
    ∃ r > 0, ∃ C ≥ 0, MixedBound η C (travel A U.b V.b (1+(U.b p).2)) (U.b p).1 r :=
  U.time_outer V hU hV hu hs he he' (U.inner_outer hp) (V.inner_outer hq)

end
end Flows.Anosov.Passage

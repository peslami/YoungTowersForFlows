module

public import Flows.Anosov.Sections.SectionRead

/-! # Exact first-return identities between the two origins -/

@[expose] public section
open Set Function
noncomputable section
namespace Flows.Anosov.Flow.Heights
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {S : Set ℝ} {L T ε : ℝ} (R : Heights A U.b)
    (P : A.ReturnBranch U.b R.I R.J S) (h : A.TwoSided U.b R.I R.J ε)
    (hc : IsCompact (R.I ×ˢ R.J)) (hg : A.Excludes (disk U.b '' (R.I ×ˢ R.J)) T)
    (hb : ∀ z ∈ R.I ×ˢ R.J, |R.s z.1 z.2| ≤ L ∧ |R.u z.1 z.2| ≤ L) (hl : 2*L < T)
include h hc hg hb hl

/-- Evaluation of the two clocks.
The stable clock is evaluated on the reference past and the
unstable clock at the inverse image of the reference future. -/
theorem read_clocks {z y t : ℝ} (hz : z ∈ R.I) (hy : y ∈ R.J)
    (ht : A.FirstPositive (disk U.b '' (R.I ×ˢ R.J)) (disk U.b (P.B z,y)) t)
    (he : A.act t (disk U.b (P.B z,y)) = disk U.b (z,P.Y y)) :
    R.futureTime (T-2*L) (P.B z) = R.stableTime (P.B z) y z (P.Y y) t ∧
    R.pastTime (T-2*L) P y = R.unstableTime (P.B z) y z (P.Y y) t := by
  have hx := interior_subset (P.inside hz)
  have hw := interior_subset (P.across hy)
  have hd := R.origin_continuity hc
  constructor
  · obtain ⟨w,hw',s,hs,hs',e⟩ := h.stable_time R hx hy hz hw ht he R.d R.hd
    have hr := R.first_origins hg hb hl.le ⟨hx,R.hd⟩ ⟨hz,interior_subset hw'⟩ hs hs'
    exact (hr.2.1.read (hc.image_of_continuousOn hd.1).isClosed
      (sub_pos.mpr hl) hr.1.le).trans e
  obtain ⟨x,hx',s,hs,hs',e⟩ := h.unstable_time R hx hy hz hw ht he R.a R.ha
  have eq : P.B R.a = x := ReturnBranch.previous h (interior_subset (P.inside R.ha))
    (interior_subset hx') hy (P.returns _ R.ha _ hy) ⟨s,hs,hs'⟩
  have hr := R.first_origins hg hb hl.le ⟨interior_subset hx',hy⟩ ⟨R.ha,hw⟩ hs hs'
  rw [pastTime,eq]
  exact (hr.2.2.2.read (hc.image_of_continuousOn hd.2).isClosed
    (sub_pos.mpr hl) hr.2.2.1.le).trans e

/-- Full returns.
The same lower bound works in both coordinates. Equality of the
real times follows from their common section flight. -/
theorem strip_returns (z : ℝ) (hz : z ∈ R.I) (y : ℝ) (hy : y ∈ R.J) :
    let c := T-2*L
    let s := R.futureTime c (P.B z)
    let u := R.pastTime c P y
    c < s ∧ c < u ∧
    A.act s (R.oS (P.B z) y) = R.oS z (P.Y y) ∧
    A.act u (R.oU (P.B z) y) = R.oU z (P.Y y) ∧
    s = u + R.D z (P.Y y) - R.D (P.B z) y := by
  obtain ⟨t,ht,he⟩ := P.returns _ hz _ hy
  have hr := R.first_origins hg hb hl.le ⟨interior_subset (P.inside hz),hy⟩
    ⟨hz,interior_subset (P.across hy)⟩ ht he
  obtain ⟨hs,hu⟩ := R.read_clocks P h hc hg hb hl hz hy ht he
  dsimp only
  rw [hs,hu]
  exact ⟨hr.1,hr.2.2.1,R.elapsed he⟩

end Flows.Anosov.Flow.Heights

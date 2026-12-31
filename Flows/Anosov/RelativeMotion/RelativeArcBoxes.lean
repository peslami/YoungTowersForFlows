module

public import Flows.Anosov.RelativeMotion.RelativeArcUniform

/-! # Comparison intervals throughout a disk -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Relative
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A} {z t c d σ r s : ℝ}

/-- Pair of stable endpoints.
Extend a short stable side to include a comparison interval. -/
theorem stable_pair (hz : z ∈ ball (0:ℝ) s) (ht : t ∈ ball (0:ℝ) s)
    (hr : 0 < r) (hrs : r < s) (hrσ : r < σ) (hd : t-z ≤ r) :
    ∃ a b p q : ℝ, a < z ∧ t < b ∧ Icc a b ⊆ ball (0:ℝ) s ∧
      Icc a b ⊆ ball z σ ∧ p ∈ Ioo a b ∧ q ∈ Ioo a b ∧ r ≤ q-p := by
  rw [mem_ball,Real.dist_eq,sub_zero,abs_lt] at hz ht
  have hp : ∃ p q, -s < p ∧ q < s ∧ z-σ < p ∧ q < z+σ ∧ p ≤ z ∧ z ≤ q ∧ r ≤ q-p := by
    rcases le_total z 0 with h|h
    · exact ⟨z,z+r,hz.1,by linarith,by linarith,by linarith,le_rfl,by linarith,by linarith⟩
    exact ⟨z-r,z,by linarith,hz.2,by linarith,by linarith,by linarith,le_rfl,by linarith⟩
  obtain ⟨p,q,hp,hq,hp',hq',hpz,hzq,hpq⟩ := hp
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hp hp')
  obtain ⟨b,hb,hb'⟩ := exists_between
    (max_lt (lt_min hq hq') (lt_min ht.2 (show t < z+σ by linarith)))
  obtain ⟨ha₁,ha₂⟩ := max_lt_iff.mp ha
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb'
  obtain ⟨hqb,htb⟩ := max_lt_iff.mp hb
  refine ⟨a,b,p,q,ha'.trans_le hpz,htb,?_,?_,⟨ha',by linarith⟩,⟨by linarith,hqb⟩,hpq⟩
  · intro v hv
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨ha₁.trans_le hv.1,hv.2.trans_lt hb₁⟩
  intro v hv
  rw [mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [hv.1,hv.2]

/-- Test arc.
Use the whole inner unstable interval and the extended stable side. -/
theorem Parameters.comparison_arc (P : Parameters A) (hU : U ∈ P.s)
    (hz : z ∈ ball (0:ℝ) U.r) (ht : t ∈ ball (0:ℝ) U.r)
    (hzt : z < t) (hr : 0 < r) (hrs : r < U.r) (hrσ : r < σ) (hd : t-z ≤ r) :
    ∃ R : TestArc P, R.U = U ∧ R.s = 0 ∧ Icc R.a R.b ⊆ ball R.y σ ∧
      R.I = ball (0:ℝ) U.r ∧ z ∈ R.J ∧ t ∈ R.J ∧ ∃ p ∈ R.J, ∃ q ∈ R.J, r ≤ q-p := by
  obtain ⟨a,b,p,q,haz,htb,hJ,hσ,hp,hq,hpq⟩ := stable_pair hz ht hr hrs hrσ hd
  have hz' : z ∈ Ioo a b := ⟨haz,hzt.trans htb⟩
  have ht' : t ∈ Ioo a b := ⟨haz.trans hzt,htb⟩
  obtain ⟨W,hW⟩ := (P.limits U hU _ (subset_refl _) _ hJ ordConnected_Icc z
    (Ioo_subset_Icc_self hz')).1
  have hh (x) (hx : x ∈ ball (0:ℝ) U.r) :
      ((x,z),0 + U.toWindow.heights.u x z) ∈ U.b.target := by
    have hk := (U.toWindow.accessible (z := (x,z)) ⟨hx,hz⟩).2.1.last
    simpa only [zero_add,Flow.Heights.u,Circulation.Form.unstableOrigin,
      Flow.advance,Flow.height,Flow.integral_x,Flow.integral_y] using hk
  exact ⟨⟨U,hU,_,convex_iff_ordConnected.mp (convex_ball _ _),subset_refl _,
    a,b,haz.trans hz'.2,hJ,Ioo a b,ordConnected_Ioo,subset_refl _,z,hz',0,hh,W,hW⟩,
    rfl,rfl,hσ,rfl,hz',ht',p,hp,q,hq,hpq⟩

/-- Subdivision.
Sum the estimates over short stable intervals. -/
theorem extend_time {u v L : ℝ}
    (hu : u ∈ ball (0:ℝ) U.r) (hv : v ∈ ball (0:ℝ) U.r) (hr : 0 < r)
    (h : ∀ a ∈ ball (0:ℝ) U.r, ∀ b ∈ ball (0:ℝ) U.r, a < b → b-a ≤ r →
      |(A.coefficients U.b).time u v a b| ≤ L * (b-a))
    (hz : z ∈ ball (0:ℝ) U.r) (ht : t ∈ ball (0:ℝ) U.r) (hzt : z < t) :
    |(A.coefficients U.b).time u v z t| ≤ L * (t-z) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-z)/r)
  replace hn := (div_lt_iff₀ hr).mp hn
  induction n generalizing t with
  | zero => simp at hn; linarith
  | succ n ih =>
    rcases le_or_gt (t-z) r with hd|hd
    · exact h z hz t ht hzt hd
    have hw : t-r ∈ ball (0:ℝ) U.r :=
      (convex_iff_ordConnected.mp (convex_ball _ _)).out hz ht
        (show t-r ∈ Icc z t from ⟨by linarith,by linarith⟩)
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    have hl := ih hw (by linarith) (by linarith)
    have ht' := h _ hw t ht (by linarith) (by linarith)
    have f := sides U
    have i := inner_labels U
    rw [Circulation.Form.split_y _ _ _ _ _ (t-r)
      (f.vertical _ (i hu) _ (i hz) _ (i hw))
      (f.vertical _ (i hu) _ (i hw) _ (i ht))
      (f.vertical _ (i hv) _ (i hz) _ (i hw))
      (f.vertical _ (i hv) _ (i hw) _ (i ht))]
    exact (abs_add_le _ _).trans ((add_le_add hl ht').trans_eq (by ring))

end Flows.Anosov.Relative

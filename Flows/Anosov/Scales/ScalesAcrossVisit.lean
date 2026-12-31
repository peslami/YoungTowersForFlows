module

public import Flows.Anosov.Scales.ScalesProjectsAcross

/-! # Crossing after a late visit -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {m n : ℕ} {l l' H K i j a b x y : ℝ} {J : Set ℝ}
    {D : Band P m l} {Q : Band P n l'}
variable {d e w : ℝ}

/-- Terminal stable diameter.
Use exponential contraction for sufficiently long passages. -/
theorem late_stable (P : Parameters A) (he : 0 < e) :
    ∀ᶠ m : ℕ in atTop, ∀ D : Band P m l, ∀ y ∈ Icc D.c D.d, ∀ z ∈ Icc D.c D.d,
      coord D.S.g m z ∈ ball (coord D.S.g m y) e := by
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop P.rate)
  have hi : Tendsto (fun m : ℕ => P.L * exp (-P.ν*m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,mul_zero] using ht.const_mul P.L
  filter_upwards [hi.eventually (gt_mem_nhds he)] with m hm
  intro D y hy z hz
  exact ((P.widths D.U m D.R D.S D.track m le_rfl).2 z (D.second hz)
    y (D.second hy)).trans_lt hm

/-- Margin in the target.
Stay in the outer disk and inside the target stable interval. -/
theorem target_margin (P : Parameters A) (hw : 0 < w) :
    ∃ e > 0, ∀ n (Q : Band P n l'), ∀ u ∈ Icc Q.a Q.b, ∀ c d,
      Icc c d ⊆ Icc Q.c Q.d → w ≤ d-c →
      let q := (u,(c+d)/2)
      q ∈ closedBall (0:ℝ × ℝ) (2*Q.U.r) ∧
      ∀ z : Coordinates, dist z (q,0) < e →
        z ∈ closedBall (0:Coordinates) (2*Q.U.r) ∧ z.1.2 ∈ Icc c d := by
  obtain ⟨U,_,hU⟩ := Finset.exists_min_image P.s (fun U => U.r) P.nonempty
  refine ⟨min U.r (w/2),lt_min U.pos (half_pos hw),?_⟩
  intro n Q u hu c d hi hcd q
  have hv : (c+d)/2 ∈ Icc c d := ⟨by linarith,by linarith⟩
  have hq : dist q 0 < Q.U.r := by
    rw [Prod.dist_eq]
    exact max_lt (Q.inner hu) (Q.stable (hi hv))
  refine ⟨hq.le.trans (by linarith [Q.U.pos]),?_⟩
  intro z hz
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hz
  constructor
  · have hp : dist ((q,(0:ℝ)):Coordinates) 0 < Q.U.r := by
      rw [Prod.dist_eq]
      exact max_lt hq (by simpa using Q.U.pos)
    exact (dist_triangle z (q,0) 0).trans (by linarith [show U.r ≤ Q.U.r from hU _ Q.member])
  have hs : dist z.1.2 ((c+d)/2) < w/2 := by
    simp only [Prod.dist_eq,max_lt_iff] at h₂
    exact h₂.1.2
  rw [Real.dist_eq,abs_lt] at hs
  constructor <;> linarith

/-- Crossing after a visit.
Choose the tolerance before choosing the initial width. -/
theorem across_visit (P : Parameters A) (H : ℝ) (hl : 0 < l) (hw : 0 < w) :
    ∃ d > 0, ∀ᶠ m : ℕ in atTop, ∀ D : Band P m l,
      ∀ x ∈ Icc D.a D.b, D.a + D.b = 2*x → ∀ y ∈ Icc D.c D.d,
      ∀ n (Q : Band P n l') (i j c e : ℝ), i < j → Icc i j ⊆ Icc Q.a Q.b → j-i < d →
      Icc c e ⊆ Icc Q.c Q.d → w ≤ e-c →
      ∀ T : ℝ, |T| ≤ H →
      let p := (coord D.S.f m x,coord D.S.g m y)
      dist (A.act T (disk (D.S.W m).b p)) (disk Q.U.b (i,(c+e)/2)) < d →
        ∃ r, ProjectsAcross D Q T p r i j (Icc c e) := by
  obtain ⟨β,hβ,hb⟩ := centered_ball P hl
  obtain ⟨ε,hε,hm⟩ := target_margin (l' := l') P hw
  obtain ⟨d,r,hd,hr,h⟩ := near_cover P H hε hβ
  refine ⟨d,hd,?_⟩
  filter_upwards [late_stable (l := l) P hr] with m hs
  intro D x hx hmid y hy n Q i j c e hij hi hlen hc hw' T hT p hh
  obtain ⟨hq,ht⟩ := hm n Q i (hi (left_mem_Icc.mpr hij.le)) c e hc hw'
  have hp := full_coord D.track le_rfl (D.first.ge hx) (D.second hy)
  have hp' : p ∈ closedBall (0:ℝ × ℝ) (2*(D.S.W m).r) := by
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le hp.1 hp.2
  obtain ⟨hj,ho,hv⟩ := h _ (D.track.2.1 m le_rfl) _ Q.member T hT p hp' _ hq hh
  refine ⟨r,hj,fun z hz => (ht _ (ho z hz)).1,hp.2,?_,hc,?_⟩
  · intro z hz
    have hy' := hs D y hy z hz
    have h₀ := at_zero (p := p) (mem_ball_self hr) hy'
    have h₁ := (ht _ (ho _ h₀)).2
    rw [hj.read h₀] at h₁
    exact ⟨hy',h₁⟩
  intro v hv'
  have h₀ : v ∈ ball i d := by
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv'.1)]
    exact (sub_le_sub_right hv'.2 i).trans_lt hlen
  obtain ⟨z,hz,hz'⟩ := hv v h₀
  obtain ⟨a,ha,he⟩ := hb m D x hmid (ball_subset_ball (min_le_left _ _) hz)
  refine ⟨a,ha,?_,?_⟩
  · rw [he]; exact ball_subset_ball (min_le_right _ _) hz
  rw [he]
  exact hz'

end Flows.Anosov.Scales

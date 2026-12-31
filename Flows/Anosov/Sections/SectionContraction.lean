module

public import Flows.Anosov.Sections.SectionStrip

/-! # Contraction of stable labels -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}

/-- Stable labels of nearby points at different heights.
The Lipschitz constant and the allowable displacement in time
are fixed before choosing the two points. -/
theorem stable_labels (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ z ∈ ball (0:Coordinates) d,
      ∀ w ∈ ball (0:Coordinates) d,
        dist z.1.2 w.1.2 ≤ C * dist (b.symm z) (b.symm w) := by
  let p := b.symm 0
  have hp : p ∈ b.source := b.map_target h₀
  have hr : p ∈ (reverseBox b).source := ⟨hp,mem_univ _⟩
  obtain ⟨C,hC,h⟩ := Heights.label_near (reverse_adapted hb) hr
  have hi : ∀ᶠ y : Coordinates × Coordinates in 𝓝 (0,0),
      y.1 ∈ b.target ∧ y.2 ∈ b.target :=
    (continuousAt_fst.eventually (eventually_mem_set.mpr (b.open_target.mem_nhds h₀))).and
      (continuousAt_snd.eventually (eventually_mem_set.mpr (b.open_target.mem_nhds h₀)))
  have ht : Tendsto (fun y : Coordinates × Coordinates => (b.symm y.1,b.symm y.2))
      (𝓝 (0,0)) (𝓝 (p,p)) :=
    ((b.symm.continuousAt h₀).comp (f := @Prod.fst Coordinates Coordinates) continuousAt_fst).tendsto.prodMk_nhds
      ((b.symm.continuousAt h₀).comp (f := @Prod.snd Coordinates Coordinates) continuousAt_snd)
  obtain ⟨d,hd,hk⟩ := Metric.mem_nhds_iff.mp (hi.and (ht.eventually h))
  refine ⟨C,d,hC,hd,?_⟩
  intro z hz w hw
  obtain ⟨⟨hz',hw'⟩,he⟩ := @hk (z,w) (by rw [mem_ball,Prod.dist_eq]; exact max_lt hz hw)
  change dist (b (b.symm z)).1.2 (b (b.symm w)).1.2 ≤ _ at he
  rwa [b.right_inv hz',b.right_inv hw'] at he

/-- Uniform contraction for two disk visits.
The departure labels have the same first coordinate. The flight
times may differ by a fixed small amount. Both final heights are
measured at the first flight time. -/
theorem stable_flight_rate (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target) :
    ∃ C c d : ℝ, 0 < C ∧ 0 < c ∧ 0 < d ∧
      ∀ u ∈ ball (0:ℝ × ℝ) d, ∀ v ∈ ball (0:ℝ × ℝ) d, v.1 = u.1 →
      ∀ w ∈ ball (0:ℝ × ℝ) d, ∀ z ∈ ball (0:ℝ × ℝ) d, ∀ t s : ℝ,
      0 ≤ t → |t-s| ≤ d → A.act t (disk b u) = disk b w →
      A.act s (disk b v) = disk b z →
      dist w.2 z.2 ≤ C * exp (-c*t) * dist u.2 v.2 := by
  obtain ⟨L,a,hL,ha,hl⟩ := stable_labels hb h₀
  obtain ⟨D,b₀,hD,hb₀,hd⟩ := two_lifts hb h₀
  obtain ⟨K,c,hK,hc,hk⟩ := Plante.rates A
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (b.open_target.mem_nhds h₀)
  let R := min r a
  have hR : 0 < R := lt_min hr ha
  let d := min b₀ (R / (4*D+2))
  have hδ : 0 < d := lt_min hb₀ (by positivity)
  have hδ' := (le_div_iff₀ (by positivity : 0 < 4*D+2)).mp
    (show d ≤ R / (4*D+2) from min_le_right _ _)
  have hδr : d < R := by nlinarith
  refine ⟨L*K*D,c,d,by positivity,hc,hδ,?_⟩
  intro u hu v hv hvu w hw z hz t s ht hts hu' hv'
  have hd' : ball (0:ℝ × ℝ) d ⊆ ball 0 b₀ := ball_subset_ball (min_le_left _ _)
  obtain ⟨hi,hj,hu₀,hv₀,hg⟩ := hd u (hd' hu) v (hd' hv)
  let α := A.advance b 0 u 0
  let β := A.advance b u v α
  change |α| ≤ D * ‖u‖ at hu₀
  change |β-α| ≤ D * ‖v-u‖ at hv₀
  have h₁ : ‖u‖ < d := by simpa only [mem_ball,dist_zero_right] using hu
  have h₂ : ‖v‖ < d := by simpa only [mem_ball,dist_zero_right] using hv
  have hα := hu₀.trans_lt (mul_lt_mul_of_pos_left h₁ hD)
  have hβ := hv₀.trans_lt (mul_lt_mul_of_pos_left
    ((norm_sub_le _ _).trans_lt (add_lt_add h₂ h₁)) hD)
  have h₃ : |t-s+β| < R := by
    apply (abs_add_le _ _).trans_lt
    linarith [(abs_sub_abs_le_abs_sub β α)]
  have h₄ : (w,α) ∈ ball (0:Coordinates) R := by
    rw [mem_ball,Prod.dist_eq]
    refine max_lt ((mem_ball.mp hw).trans hδr) ?_
    change dist α 0 < R
    rw [Real.dist_eq,sub_zero]
    nlinarith
  have h₅ : (z,t-s+β) ∈ ball (0:Coordinates) R := by
    rw [mem_ball,Prod.dist_eq]
    refine max_lt ((mem_ball.mp hz).trans hδr) ?_
    change dist (t-s+β) 0 < R
    rwa [Real.dist_eq,sub_zero]
  have h₆ : ball (0:Coordinates) R ⊆ b.target :=
    (ball_subset_ball (min_le_left _ _)).trans hr'
  have h₇ : ball (0:Coordinates) R ⊆ ball 0 a := ball_subset_ball (min_le_right _ _)
  have h₈ := hl (w,α) (h₇ h₄) (z,t-s+β) (h₇ h₅)
  obtain ⟨γ,hγ,h₀',h₁',hs⟩ := Relative.speed_arc hb hj hg hvu
  have hh := hγ.distance (hk t ht).1 (by positivity) hs
  rw [h₀',h₁',hb.2.2.2.1 _ _ hi.last,hb.2.2.2.1 _ _ hj.last] at hh
  have hf : A.act t (A.act α (disk b u)) = b.symm (w,α) := by
    rw [A.add,add_comm,← A.add,hu',hb.2.2.2.1 _ _ (h₆ h₄)]
    rfl
  have hf' : A.act t (A.act β (disk b v)) = b.symm (z,t-s+β) := by
    rw [A.add,show t + β = (t-s+β)+s by ring,← A.add,hv',hb.2.2.2.1 _ _ (h₆ h₅)]
    rfl
  have hn : ‖v-u‖ = dist u.2 v.2 := by
    rw [← dist_eq_norm,Prod.dist_eq,hvu,dist_self,max_eq_right dist_nonneg,dist_comm]
  change dist (A.act t (A.act α (disk b u))) (A.act t (A.act β (disk b v))) ≤ _ at hh
  rw [hf,hf',hn] at hh
  exact h₈.trans ((mul_le_mul_of_nonneg_left hh hL.le).trans_eq (by ring))

variable {I J : Set ℝ} {x y u w v z ε : ℝ}

/-- The times of any two first visits from one stable plaque.
The second return is compared to the continuation from the first point. -/
theorem Whole.clocks (h : A.Whole b I J ε)
    (hx : x ∈ I) (hy : y ∈ J) (hu : u ∈ I) (hw : w ∈ J) (hv : v ∈ J)
    {t s : ℝ}
    (ht : A.FirstPositive (disk b '' (I ×ˢ J)) (disk b (x,y)) t)
    (he : A.act t (disk b (x,y)) = disk b (u,w))
    (hs : A.FirstPositive (disk b '' (I ×ˢ J)) (disk b (x,v)) s) : |t-s| ≤ ε := by
  obtain ⟨τ,Y,k,hk⟩ := h x hx y hy u hu w hw t ht he
  rw [hs.unique (hk v hv).2,abs_sub_comm]
  exact k.shift v hv

/-- Stable contraction on a return rectangle. -/
def Shrinks (A : Flow M) (b : Chart M) (I J : Set ℝ) (ρ : ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ J, ∀ v ∈ J, ∀ u ∈ I, ∀ w ∈ J, ∀ z ∈ J,
    A.Link b I J x y u w → A.Link b I J x v u z → dist w z ≤ ρ * dist y v

/-- Short radii and late first visits give contraction.
Choose the desired coefficient before fixing the time threshold
or shrinking the rectangle. -/
theorem shrinks_near (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ d > 0, ∃ T : ℝ, ∀ r : ℝ, 0 < r → r ≤ d → ∀ ε : ℝ, ε ≤ d →
      ∀ I J : Set ℝ, I ×ˢ J ⊆ Icc (-2*r) (2*r) ×ˢ Icc (-2*r) (2*r) →
        A.Excludes (disk b '' (I ×ˢ J)) T → A.Whole b I J ε → A.Shrinks b I J ρ := by
  obtain ⟨C,c,d,hC,hc,hd,h⟩ := stable_flight_rate hb h₀
  let T := -log (ρ/C) / c
  refine ⟨d/4,by positivity,T,?_⟩
  intro r hr hr' ε hε I J hm hg hs x hx y hy v hv u hu w hw z hz h₁ h₂
  obtain ⟨t,ht,ht'⟩ := h₁
  obtain ⟨s,hs',hs''⟩ := h₂
  have hi {l a : ℝ} (hl : l ∈ I) (ha : a ∈ J) : (l,a) ∈ ball (0:ℝ × ℝ) d := by
    have hf := hm (show (l,a) ∈ I ×ˢ J from ⟨hl,ha⟩)
    exact mem_ball.mpr ((mem_closedBall.mp (in_outer hf.1 hf.2)).trans_lt (by linarith))
  have hT : T < t := by
    by_contra! hn
    exact hg _ (mem_image_of_mem _ (show (x,y) ∈ I ×ˢ J from ⟨hx,hy⟩)) _ ⟨ht.1,hn⟩ ht.2.1
  have he : C * exp (-c*t) ≤ ρ := by
    rw [← le_div_iff₀' hC,← exp_log (div_pos hρ hC),exp_le_exp]
    linarith [(div_lt_iff₀ hc).mp hT]
  have hts := hs.clocks hx hy hu hw hv ht ht' hs'
  refine (h _ (hi hx hy) _ (hi hx hv) rfl _ (hi hu hw) _ (hi hu hz) t s ht.1.le
    (hts.trans (by linarith)) ht' hs'').trans ?_
  exact mul_le_mul_of_nonneg_right he dist_nonneg

end Flows.Anosov.Flow

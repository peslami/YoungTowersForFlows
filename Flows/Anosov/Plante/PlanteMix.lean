module

public import Flows.Anosov.Plante.PlanteJoining

/-! # A two-return criterion for topological mixing -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante
open Flows.Anosov.Circulation.Plante
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {K c ρ δ ε t s : ℝ} {p q : M} {U V : Set M}

/-- Initial passage.
Start with a sufficiently late visit to the target neighborhood. -/
theorem start (ht : A.Transitive) (hρ : 0 < ρ) (hε : 0 < ε) (hc : 0 < c) (K : ℝ)
    (p q : M) : ∃ t, 0 ≤ t ∧ Buffered A p q ρ ε K c t := by
  have he : ∀ᶠ t in atTop, 0 ≤ t ∧ K*exp (-c*t) < ε/4 :=
    (eventually_ge_atTop 0).and ((decay K hc).eventually (gt_mem_nhds (by positivity)))
  obtain ⟨T,hT⟩ := eventually_atTop.1 he
  obtain ⟨t,ht',x,hx,hx'⟩ := late ht (isOpen_ball (x := p) (ε := ρ/2))
    ⟨p,mem_ball_self (by positivity)⟩ (isOpen_ball (x := q) (ε := ε/2))
    ⟨q,mem_ball_self (by positivity)⟩ T
  rw [mem_ball] at hx hx'
  exact ⟨t,(hT t ht').1,x,hx,by linarith [(hT t ht').2]⟩

/-- Time tolerance.
Use continuity of the flow near the target at time zero. -/
theorem tolerance (A : Flow M) (hv : IsOpen V) (hq : q ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x t, dist x q < ε → |t| ≤ ε → A.act t x ∈ V := by
  have hh : (0,q) ∈ Function.uncurry A.act ⁻¹' V := by
    simp only [mem_preimage,Function.uncurry_apply_pair,A.zero,hq]
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (hv.preimage A.joint) (0,q) hh
  refine ⟨r/2,by positivity,fun x t hx ht => h (show (t,x) ∈ ball (0,q) r from ?_)⟩
  rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero]
  exact max_lt (by linarith) (by linarith)

/-- Passages near all large times.
Use the two returns to obtain two separated ranges of increments. -/
theorem near_hits (ht : A.Transitive) (hj : LocalProduct A) (hd : TwoReturns A)
    (hε : 0 < ε) (hu : IsOpen U) (hp : p ∈ U) (q : M) :
    ∀ᶠ s in atTop, ∃ t, Hit A U (ball q ε) t ∧ |t-s| ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := hd (ε/2) (by positivity)
  let e := min δ ε / 4
  have he : 0 < e := by unfold e; positivity
  have he' : 2*e < δ := by unfold e; linarith [min_le_left δ ε]
  have he'' : 2*e ≤ ε/2 := by unfold e; linarith [min_le_right δ ε]
  obtain ⟨K,c,r,hK,hc,hr,hjoin⟩ := hj _ he
  obtain ⟨R,hR,hU⟩ := Metric.isOpen_iff.mp hu p hp
  let ρ := min r R
  have hρ : 0 < ρ := lt_min hr hR
  have hjoin' : Joins A e K c ρ :=
    fun x y s t hs ht h => hjoin x y s t hs ht (h.trans_le (min_le_left _ _))
  obtain ⟨T,hT,hs⟩ := start ht hρ hε hc K p q
  have hl : ∀ᶠ s in atTop, 1/c+e ≤ s ∧ K*exp (-c*s) < ρ/4 :=
    (eventually_ge_atTop _).and ((decay K hc).eventually (gt_mem_nhds (by positivity)))
  obtain ⟨L,hL⟩ := eventually_atTop.1 hl
  obtain ⟨u,v,hu',hg,hg',hx,hy⟩ :=
    h (ball p (ρ/4)) isOpen_ball ⟨p,mem_ball_self (by positivity)⟩ L
  have hv' : L ≤ v := by linarith
  have h₀ : 0 < 1/c := by positivity
  have hm : Steps (Buffered A p q ρ ε K c) T (u-e) (u+e) (v-e) (v+e) ε := by
    refine ⟨by linarith [(hL u hu').1],by linarith,by linarith,by linarith,by linarith,
      hs,?_,?_⟩
    · intro t ht' hb
      have h₁ := hL _ hu'
      exact hjoin'.prepend hc hK (hT.trans ht') hb (by linarith) h₁.1 h₁.2 hx
    intro t ht' hb
    have h₁ := hL _ hv'
    exact hjoin'.prepend hc hK (hT.trans ht') hb (by linarith) h₁.1 h₁.2 hy
  filter_upwards [hm.cover] with s hh
  obtain ⟨t,⟨x,hx,hx'⟩,hh⟩ := hh
  have hR' : ρ ≤ R := min_le_right _ _
  exact ⟨t,⟨x,hU (mem_ball.mpr (by linarith)),mem_ball.mpr
    (by linarith [show 0 < K*exp (-c*t) from by positivity])⟩,hh⟩

/-- Mixing from two returns.
Absorb the last time discrepancy inside the target neighborhood. -/
theorem mixing (ht : A.Transitive) (hj : LocalProduct A) (hd : TwoReturns A) :
    A.TopMixing := by
  rintro U V hu ⟨p,hp⟩ hv ⟨q,hq⟩
  obtain ⟨ε,he,h⟩ := tolerance A hv hq
  apply eventually_atTop.mp
  filter_upwards [near_hits ht hj hd he hu hp q] with s hs
  obtain ⟨t,⟨x,hx,hx'⟩,ht⟩ := hs
  have h₁ := h _ (s-t) (mem_ball.mp hx') ((abs_sub_comm s t).le.trans ht)
  rw [A.add,sub_add_cancel] at h₁
  exact ⟨x,hx,h₁⟩

end Flows.Anosov.Flow.Plante

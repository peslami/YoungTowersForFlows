module

public import Flows.Anosov.Plante.PlanteLegs

/-! # Pairs of returns from alternating stable and unstable sides -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante
open Flows.Anosov.Circulation.Plante
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {K c ρ δ ε t s : ℝ} {p q : M} {U V : Set M}


/-- Asymptotic loop.
Alternate backward and forward asymptotic pairs with a displacement on the final side. -/
def Loop (A : Flow M) (r : ℝ) : Prop :=
  ∃ x y z w : M,
    Tendsto (fun t => dist (A.act (-t) x) (A.act (-t) y)) atTop (𝓝 0) ∧
    Tendsto (fun t => dist (A.act t y) (A.act t z)) atTop (𝓝 0) ∧
    Tendsto (fun t => dist (A.act (-t) z) (A.act (-t) w)) atTop (𝓝 0) ∧
    Tendsto (fun t => dist (A.act t w) (A.act t (A.act r x))) atTop (𝓝 0)

/-- Small loops.
Require nonzero displacements of arbitrarily small magnitude. -/
def SmallLoops (A : Flow M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r, 0 < |r| ∧ |r| ≤ ε ∧ Loop A r

/-- Two pairings of the passages.
Use the same incoming and outgoing passages in two orders around the loop. -/
theorem Loop.pairings (ht : A.Transitive) (hj : LocalProduct A)
    {r : ℝ} (hl : Loop A r) (hδ : 0 < δ) (p : M) (hε : 0 < ε) (R : ℝ) :
    ∃ t, Leg A ε R p p t (7*δ) ∧ Leg A ε R p p (t+r) (7*δ) := by
  obtain ⟨x,y,z,w,h₁,h₂,h₃,h₄⟩ := hl
  obtain ⟨K,c,ρ,_,hc,hρ,hjoin⟩ := hj _ hδ
  let h := min ρ ε / 4
  have hh : 0 < h := by unfold h; positivity
  have hρ' : 4*h ≤ ρ := by unfold h; linarith [min_le_left ρ ε]
  have he : 4*h ≤ ε := by unfold h; linarith [min_le_right ρ ε]
  obtain ⟨S,hS⟩ := eventually_atTop.mp ((decay K hc).eventually (ge_mem_nhds hh))
  let T := max (max S R) δ
  have hT : δ ≤ T := le_max_right _ _
  have hT' : R ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hk : ∀ u, T ≤ u → K*exp (-c*u) ≤ h :=
    fun u hu => hS _ ((le_max_left _ _).trans ((le_max_left _ _).trans hu))
  obtain ⟨a,hx,hy⟩ := incoming ht hj h₁ hδ hh T p
  obtain ⟨b,hy',hz⟩ := outgoing ht hj h₂ hδ hh T p
  obtain ⟨d,hz',hw⟩ := incoming ht hj h₃ hδ hh T p
  obtain ⟨e,hw',hx'⟩ := outgoing_shift ht hj h₄ hδ hh T p
  have h₂ : 2*h ≤ ρ := by linarith
  have h₃ : 2*(h+h) ≤ ρ := by linarith
  have ht' := hδ.le.trans hT
  have hu := (hy.append hy' hjoin ht' hT h₂ hk).append
    (hw.append hw' hjoin ht' hT h₂ hk) hjoin ht' hT h₃ hk
  have hv := (hx.append hx' hjoin ht' hT h₂ hk).append
    (hz'.append hz hjoin ht' hT h₂ hk) hjoin ht' hT h₃ hk
  have h₀ : h+h+h ≤ ε := by linarith
  rw [show a+(e+r)+(d+b) = a+b+(d+e)+r by ring] at hv
  rw [show δ+δ+δ+(δ+δ+δ)+δ = 7*δ by ring] at hu hv
  exact ⟨_,hu.weaken h₀ hT',hv.weaken h₀ hT'⟩

/-- Separated returns.
Choose the time tolerance small compared with the loop displacement. -/
theorem returns (ht : A.Transitive) (hj : LocalProduct A) (hl : SmallLoops A) :
    TwoReturns A := by
  intro ε hε
  obtain ⟨r,hr,he,h⟩ := hl (ε/2) (half_pos hε)
  refine ⟨|r|/2,half_pos hr,?_⟩
  rintro U hu ⟨p,hp⟩ T
  obtain ⟨e,he',hU⟩ := Metric.isOpen_iff.mp hu p hp
  obtain ⟨s,⟨u,hu',hu'',x,hx,hx'⟩,v,hv',hv'',y,hy,hy'⟩ :=
    h.pairings ht hj (show 0 < |r|/28 by positivity) p he' T
  rw [abs_le] at hu'' hv''
  have hx'' : Hit A U U u := ⟨x,hU hx,hU hx'⟩
  have hy'' : Hit A U U v := ⟨y,hU hy,hU hy'⟩
  rcases le_total 0 r with h₀|h₀
  · rw [abs_of_nonneg h₀] at *
    exact ⟨u,v,hu',by linarith,by linarith,hx'',hy''⟩
  rw [abs_of_nonpos h₀] at *
  exact ⟨v,u,hv',by linarith,by linarith,hy'',hx''⟩

/-- Mixing from small loops.
Apply the two-return criterion to the paired passages. -/
theorem mixing_of_loops (ht : A.Transitive) (hj : LocalProduct A) (hl : SmallLoops A) :
    A.TopMixing :=
  mixing ht hj (returns ht hj hl)

end Flows.Anosov.Flow.Plante

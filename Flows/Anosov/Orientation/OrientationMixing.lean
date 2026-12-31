module

public import Flows.Anosov.Orientation.OrientationTransitive

/-! # Topological mixing on a double cover -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Double.Lifts
open Flow.Plante
variable {M N : Type} [MetricSpace M] [MetricSpace N]
    [ChartedSpace Space M] [ChartedSpace Space N] {A : Flow M} {B : Flow N}
    {p : Double M N} {U V : Set N}

/-- Repeated terminal sheet.
Among three equally spaced late times two lead to the same sheet. -/
theorem pair (h : p.Lifts A B) (ht : A.TopMixing)
    (x : N) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) (T : ℝ) :
    ∃ (q : N) (s t : ℝ), T ≤ s ∧ d ≤ t-s ∧ t-s ≤ 2*d ∧
      Hit B (ball x r) (ball q r) s ∧ Hit B (ball x r) (ball q r) t := by
  let W := ball x r ∩ p.twin ⁻¹' ball (p.twin x) r
  have ho : IsOpen W := isOpen_ball.inter (isOpen_ball.preimage p.flip)
  have hn : W.Nonempty := ⟨x,mem_ball_self hr,mem_ball_self hr⟩
  have he : ∀ᶠ t in atTop, T ≤ t ∧
      (Hit B (ball x r) (ball x r) t ∨ Hit B (ball x r) (ball (p.twin x) r) t) := by
    filter_upwards [eventually_ge_atTop T,h.passage ht isOpen_ball
      ⟨x,mem_ball_self hr⟩ ho hn] with t h₁ h₂
    refine ⟨h₁,?_⟩
    rcases h₂ with ⟨z,hz,hz'⟩|⟨z,hz,w,hw,he⟩
    · exact .inl ⟨z,hz,hz'.1⟩
    exact .inr ⟨z,hz,he ▸ hw.2⟩
  obtain ⟨s,hs⟩ := eventually_atTop.1 he
  obtain ⟨h₀,ha⟩ := hs s le_rfl
  obtain ⟨h₁,hb⟩ := hs (s+d) (by linarith)
  obtain ⟨_,hc⟩ := hs (s+2*d) (by linarith)
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact ⟨x,s,s+d,h₀,by linarith,by linarith,ha,hb⟩
  · rcases hc with hc|hc
    · exact ⟨x,s,s+2*d,h₀,by linarith,by linarith,ha,hc⟩
    exact ⟨p.twin x,s+d,s+2*d,h₁,by linarith,by linarith,hb,hc⟩
  · rcases hc with hc|hc
    · exact ⟨x,s+d,s+2*d,h₁,by linarith,by linarith,hb,hc⟩
    exact ⟨p.twin x,s,s+2*d,h₀,by linarith,by linarith,ha,hc⟩
  exact ⟨p.twin x,s,s+d,h₀,by linarith,by linarith,ha,hb⟩

/-- Nearby return times.
Apply local product structure to the two passages. -/
theorem two_returns (h : p.Lifts A B) (ht : A.TopMixing) : TwoReturns B := by
  intro ε hε
  let d := ε/3
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨K,c,ρ,_,hc,hρ,hj⟩ := local_product B (d/4) (by positivity)
  refine ⟨d/2,half_pos hd,?_⟩
  rintro U hu ⟨x,hx⟩ R
  obtain ⟨s,hs,hU⟩ := Metric.isOpen_iff.mp hu x hx
  let r := min ρ s / 2
  have hr : 0 < r := by unfold r; positivity
  have h₀ : r+r ≤ s := by unfold r; linarith [min_le_right ρ s]
  have h₁ : 2*r ≤ ρ := by unfold r; linarith [min_le_left ρ s]
  have he : ∀ᶠ t in atTop, R ≤ t ∧ d/4 ≤ t ∧ K*exp (-c*t) ≤ r :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((decay K hc).eventually (ge_mem_nhds hr)))
  obtain ⟨T,hT⟩ := eventually_atTop.1 he
  obtain ⟨hR,hT',_⟩ := hT T le_rfl
  obtain ⟨q,u,v,hu',hg,hg',ha,hb⟩ := h.pair ht x hr hd T
  obtain ⟨t,ht',hw⟩ := late (h.transitive ht) isOpen_ball ⟨q,mem_ball_self hr⟩
    isOpen_ball ⟨x,mem_ball_self hr⟩ T
  have hl : Leg B r T q x t 0 := ⟨t,ht',by simp,hw⟩
  have hh (a : ℝ) (hₐ : T ≤ a) (ha : Hit B (ball x r) (ball q r) a) :
      ∃ b, R ≤ b ∧ |b-(a+t)| ≤ d/4 ∧ Hit B U U b := by
    have hm : Leg B r T x q a 0 := ⟨a,hₐ,by simp,ha⟩
    obtain ⟨b,hb,hb',z,hz,hz'⟩ := hm.append hl hj (by linarith) hT' h₁
      (fun w hw => (hT w hw).2.2)
    exact ⟨b,hR.trans hb,by simpa using hb',z,hU (ball_subset_ball h₀ hz),
      hU (ball_subset_ball h₀ hz')⟩
  obtain ⟨a,ha',ha'',hA⟩ := hh u hu' ha
  obtain ⟨b,_,hb'',hB⟩ := hh v (by linarith) hb
  rw [abs_le] at ha'' hb''
  exact ⟨a,b,ha',by linarith,by linarith [show 3*d = ε by unfold d; ring],hA,hB⟩

/-- Mixing of the lifted action.
Use transitivity and the two return times. -/
theorem topMixing (h : p.Lifts A B) (ht : A.TopMixing) : B.TopMixing :=
  mixing (h.transitive ht) (local_product B) (h.two_returns ht)

end Flows.Anosov.Double.Lifts

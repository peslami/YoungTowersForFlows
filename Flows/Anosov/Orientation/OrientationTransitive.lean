module

public import Flows.Anosov.Orientation.OrientationReturns

/-! # Transitivity of a connected double cover -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Double.Lifts
open Flow.Plante
variable {M N : Type} [MetricSpace M] [MetricSpace N]
    [ChartedSpace Space M] [ChartedSpace Space N] {A : Flow M} {B : Flow N}
    {p : Double M N} {U V : Set N}

/-- Passages within a product neighborhood.
Join suitable returns of the two open sets using local product structure. -/
theorem nearby (h : p.Lifts A B) (ht : A.TopMixing) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : N, ∀ U V : Set N, IsOpen U → U.Nonempty →
      IsOpen V → V.Nonempty → U ⊆ ball x r → V ⊆ ball x r →
        ∃ t, 0 ≤ t ∧ Hit B U V t := by
  obtain ⟨K,c,ρ,_,hc,hρ,hj⟩ := local_product B 1 zero_lt_one
  refine ⟨ρ/2,half_pos hρ,?_⟩
  rintro x U V hu ⟨y,hy⟩ hv ⟨z,hz⟩ hs hs'
  obtain ⟨r,hr,hU⟩ := Metric.isOpen_iff.mp hu y hy
  obtain ⟨s,hs₀,hV⟩ := Metric.isOpen_iff.mp hv z hz
  have he : ∀ᶠ t in atTop, 1 ≤ t ∧ K*exp (-c*t) < min (r/2) (s/2) :=
    (eventually_ge_atTop _).and ((decay K hc).eventually
      (gt_mem_nhds (lt_min (half_pos hr) (half_pos hs₀))))
  obtain ⟨T,hT⟩ := eventually_atTop.1 he
  obtain ⟨u,hu',a,ha,ha'⟩ := h.returns ht isOpen_ball
    ⟨y,mem_ball_self (half_pos hr)⟩ T
  obtain ⟨v,hv',b,hb,hb'⟩ := h.returns ht isOpen_ball
    ⟨z,mem_ball_self (half_pos hs₀)⟩ T
  obtain ⟨hu₁,hu₂⟩ := hT u hu'
  obtain ⟨hv₁,hv₂⟩ := hT v hv'
  have ht₁ := mem_ball.mp (hs (hU (ball_subset_ball (half_le_self hr.le) ha')))
  have ht₂ := mem_ball.mp (hs' (hV (ball_subset_ball (half_le_self hs₀.le) hb)))
  obtain ⟨w,t,hw,hw₁,hw₂⟩ := hj a b u v (by linarith) (by linarith)
    (by linarith [dist_triangle_right (B.act u a) b x])
  rw [abs_le] at hw
  refine ⟨t,by linarith,w,hU (mem_ball.mpr ?_),hV (mem_ball.mpr ?_)⟩
  · linarith [dist_triangle w a y,mem_ball.mp ha,hu₂.trans_le (min_le_left _ _)]
  linarith [dist_triangle (B.act t w) (B.act v b) z,mem_ball.mp hb',hv₂.trans_le (min_le_right _ _)]

/-- Reachable points.
Take the closure of the forward saturation of an open set. -/
def reachable (B : Flow N) (U : Set N) : Set N :=
  {x | ∀ V : Set N, IsOpen V → x ∈ V → ∃ t, 0 ≤ t ∧ Hit B U V t}

/-- Closedness of the reachable set.
Use the neighborhood criterion for membership. -/
theorem closed (B : Flow N) (U : Set N) : IsClosed (reachable B U) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ¬ ∀ V : Set N, IsOpen V → x ∈ V → ∃ t, 0 ≤ t ∧ Hit B U V t at hx
  push Not at hx
  obtain ⟨V,ho,hx,hh⟩ := hx
  refine mem_of_superset (ho.mem_nhds hx) ?_
  intro y hy h
  obtain ⟨t,ht,he⟩ := h V ho hy
  exact hh t ht he

/-- Openness of the reachable set.
Apply nearby passages to points reached from the initial open set. -/
theorem opened (h : p.Lifts A B) (ht : A.TopMixing) (hu : IsOpen U) :
    IsOpen (reachable B U) := by
  obtain ⟨r,hr,hh⟩ := h.nearby ht
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨s,hs,z,hz,hz'⟩ := hx _ isOpen_ball (mem_ball_self hr)
  let W := ball x r ∩ B.act (-s) ⁻¹' U
  have ho : IsOpen W := isOpen_ball.inter (hu.preimage (B.spatial (-s)).continuous)
  have hn : W.Nonempty := ⟨B.act s z,hz',by
    rwa [mem_preimage,B.add,neg_add_cancel,B.zero]⟩
  refine mem_of_superset (ball_mem_nhds x hr) ?_
  intro y hy V hv hy'
  obtain ⟨t,ht',w,hw,hw'⟩ := hh x W (ball x r ∩ V) ho hn (isOpen_ball.inter hv)
    ⟨y,hy,hy'⟩ inter_subset_left inter_subset_left
  refine ⟨t+s,add_nonneg ht' hs,B.act (-s) w,hw.2,?_⟩
  rw [B.add,add_neg_cancel_right]; exact hw'.2

/-- Transitivity of the lift.
Use connectedness to reach every open set. -/
theorem transitive (h : p.Lifts A B) (ht : A.TopMixing) : B.Transitive := by
  let := B.connected
  rintro U V hu ⟨x,hx⟩ hv ⟨y,hy⟩
  have hc : IsClopen (reachable B U) := ⟨closed B U,h.opened ht hu⟩
  have he : x ∈ reachable B U := fun W _ hw => ⟨0,le_rfl,x,hx,by rwa [B.zero]⟩
  have hm : y ∈ reachable B U := by rw [hc.eq_univ ⟨x,he⟩]; trivial
  exact hm V hv hy

end Flows.Anosov.Double.Lifts

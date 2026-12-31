module

public import Flows.Anosov.Plante.PlanteSectionVisits

/-! # Full support under mixing -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {a : Axis} {x y z : G.level 0}

/-- Opposite direction.
Exchange the stable and unstable axes. -/
def Axis.other : Axis → Axis
  | .stable => .unstable
  | .unstable => .stable

/-- Reversal of time.
The signed iterate changes sign under the exchange. -/
theorem Axis.other_step (a : Axis) (n : ℕ) :
    a.other.step n = -(a.step n) := by cases a <;> simp [other,step]

/-- Crossing of two plaques.
Combine coordinates from the two given interior points. -/
theorem Square.cross (Q : G.Square) (a : Axis) (hx : x ∈ Q.core) (hy : y ∈ Q.core) :
    ∃ z ∈ Q.core, Q.coord a x = Q.coord a z ∧ Q.coord a.other y = Q.coord a.other z := by
  let u := a.pair (a.along (Q.d.chart y)) (a.label (Q.d.chart x))
  have h : u ∈ ball Q.z Q.r := by
    have h₁ : dist (Q.d.chart x) Q.z < Q.r := mem_ball.mp hx.2
    have h₂ : dist (Q.d.chart y) Q.z < Q.r := mem_ball.mp hy.2
    rw [a.metric,max_lt_iff] at h₁ h₂
    unfold u
    rw [mem_ball,a.metric,a.pair_along,a.pair_label,max_lt_iff]
    exact ⟨h₂.1,h₁.2⟩
  have he := Q.inside (ball_subset_closedBall h)
  refine ⟨Q.d.chart.symm u,⟨Q.d.chart.map_target he,?_⟩,?_,?_⟩
  · change Q.d.chart (Q.d.chart.symm u) ∈ ball Q.z Q.r
    rwa [Q.d.chart.right_inv he]
  · rw [Square.coord,Square.coord,Q.d.chart.right_inv he]
    exact (a.pair_label _ _).symm
  rw [Square.coord,Square.coord,Q.d.chart.right_inv he]
  cases a <;> rfl

section
open Cover
variable (B : G.Cover) (a : Axis)

/-- Density of the support.
Use section visits and contraction of the opposite plaques. -/
theorem Cover.support_hits (ht : A.TopMixing) {U : Set (G.level 0)}
    (hu : IsOpen U) (hn : U.Nonempty) :
    ∃ x ∈ U, B.InSupport a x := by
  obtain ⟨p,hp⟩ := B.supported a
  obtain ⟨Q,hQ⟩ := Square.nearby p
  obtain ⟨x,hx⟩ := hn
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hx)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Q.contract a.other (half_pos hr))
  obtain ⟨n,hn,y,hy,he⟩ := section_visits a ht isOpen_ball ⟨x,mem_ball_self (half_pos hr)⟩
    Q.opened ⟨p,hQ⟩ N
  obtain ⟨z,hz,ha,hb⟩ := Q.cross a hQ he
  have hc := hN n hn _ (Q.core_sub he) _ (Q.core_sub hz) hb
  rw [a.other_step,moveInt_add,neg_add_cancel,moveInt_zero] at hc
  have hd : B.InSupport a (G.moveInt (-(a.step n)) z) := by
    apply InSupport.pull (k := n)
    rw [moveInt_add,add_neg_cancel,moveInt_zero]
    exact hp.along hQ hz ha
  exact ⟨_,hs (mem_ball.mpr ((dist_triangle _ y _).trans_lt
    ((add_lt_add ((dist_comm _ y).trans_lt hc) (mem_ball.mp hy)).trans_eq (add_halves r)))),hd⟩

/-- Full support.
The support is closed and meets every nonempty open set. -/
theorem Cover.full_support (ht : A.TopMixing) (x : G.level 0) : B.InSupport a x := by
  by_contra h
  obtain ⟨y,hy,h'⟩ := B.support_hits a ht
    (B.local_closed a (fun m => 0 < m)).isOpen_compl ⟨x,h⟩
  exact hy h'

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral

module

public import Flows.Anosov.Passages.PassageSmooth

/-! # Restriction to smaller regular boxes -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Flows.Anosov.Charts Heights
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {p : M} {η : ℝ} {b d : Chart M}

/-- Restriction preserving a local condition.
Shrink the larger closed box inside the prescribed neighborhood. -/
theorem box_near {Q : Chart M → M → Prop} (hd : A.Adapted d) (hp : p ∈ d.source)
    (hz : d p = 0) (hr : ∀ᶠ q in 𝓝 p, Q d q) :
    ∃ W : Box A, p ∈ W.core ∧ ∀ q ∈ W.outerBox, Q W.b q := by
  have h₀ : (0:Coordinates) ∈ d.target := hz ▸ d.map_source hp
  obtain ⟨N⟩ := neighborhood hd h₀ zero_lt_one
  have ht := (d.symm.continuousAt h₀).tendsto
  rw [← hz,d.left_inv hp] at ht
  rw [hz] at ht
  obtain ⟨a,ha,hu⟩ := nhds_basis_closedBall.mem_iff.mp (d.open_target.mem_nhds h₀)
  obtain ⟨e,he,hs⟩ := nhds_basis_closedBall.mem_iff.mp (lift_near hd h₀)
  obtain ⟨c,hc,hf⟩ := nhds_basis_closedBall.mem_iff.mp (ht.eventually hr)
  let r := min (min a e) (min c N.ρ)/4
  have h : 0 < r := by have := N.radius; unfold r; positivity
  have hm : 2*r < min (min a e) (min c N.ρ) := by unfold r at *; linarith
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hm
  obtain ⟨ha',he'⟩ := lt_min_iff.mp h₁
  obtain ⟨hc',hn⟩ := lt_min_iff.mp h₂
  let W : Window A := ⟨d,hd,r,h,(closedBall_subset_closedBall ha'.le).trans hu,
    fun z h => hs (closedBall_subset_closedBall he'.le h)⟩
  have hl : W.r ≤ 1 := by change r ≤ 1; linarith [N.size]
  refine ⟨⟨W,hl,?_⟩,⟨hp,?_⟩,?_⟩
  · intro u hu v hv
    obtain ⟨h₃,h₄⟩ := N.lifts u (closedBall_subset_ball hn hu) v (closedBall_subset_ball hn hv)
    exact ⟨h₃,lt_of_lt_of_le h₄ (by linarith [N.short])⟩
  · change d p ∈ ball 0 r
    rw [hz]
    exact mem_ball_self h
  intro q hq
  have hh : Q d (d.symm (d q)) :=
    hf (closedBall_subset_closedBall hc'.le hq.2)
  rw [d.left_inv hq.1] at hh
  exact hh

/-- Regular box at a center.
Keep chart regularity throughout the larger box. -/
theorem regular_box (hd : A.Adapted d) (hp : p ∈ d.source)
    (hz : d p = 0) (hr : ChartRegular η d p) :
    ∃ W : Box A, p ∈ W.core ∧ ∀ q ∈ W.outerBox, ChartRegular η W.b q :=
  box_near (Q := ChartRegular η) hd hp hz hr.near

end Flows.Anosov.Passage

module

public import Flows.Anosov.Geometry.HeightsUniform

/-! # Nested boxes with both height origins -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Heights
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M}

/-- Two admissible routes.
Take both orders of the two strong sides from the center. -/
def Both (A : Flow M) (b : Chart M) (z : ℝ × ℝ) :=
  A.Inside b 0 (0,z.2) 0 ∧
  A.Inside b (0,z.2) z (A.advance b 0 (0,z.2) 0) ∧
  A.Inside b 0 (z.1,0) 0 ∧
  A.Inside b (z.1,0) z (A.advance b 0 (z.1,0) 0)

/-- Nested flow boxes.
Include a larger coordinate neighborhood for constructing the origins. -/
structure Window (A : Flow M) where
  b : Chart M
  adapted : A.Adapted b
  r : ℝ
  pos : 0 < r
  outer : closedBall 0 (2*r) ⊆ b.target
  sides : ∀ z ∈ closedBall (0:ℝ × ℝ) (2*r), Both A b z

/-- Admissibility near the center.
Control the four lifted sides inside the chart. -/
theorem lift_near (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0, Both A b z := by
  have hx : Tendsto (fun z : ℝ × ℝ => (z.1,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  have hy : Tendsto (fun z : ℝ × ℝ => ((0:ℝ),z.2)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto
  have ht : Tendsto (fun _ : ℝ × ℝ => (0:ℝ)) (𝓝 0) (𝓝 0) := tendsto_const_nhds
  have hv : Tendsto (fun _ : ℝ × ℝ => (0:ℝ × ℝ)) (𝓝 0) (𝓝 0) := tendsto_const_nhds
  exact (hb.inside h₀ hv hy ht).and
    ((hb.inside h₀ hy tendsto_id (hb.advance_limit h₀ hv hy ht)).and
    ((hb.inside h₀ hv hx ht).and
      (hb.inside h₀ hx tendsto_id (hb.advance_limit h₀ hv hx ht))))

section
open Window
variable (W : Window A)

/-- Inner open box.
Use the smaller coordinate ball. -/
def Window.core := W.b.source ∩ W.b ⁻¹' ball 0 W.r

/-- Openness of the smaller box.
Use continuity of the chart on its source. -/
theorem Window.open_core : IsOpen W.core := W.b.isOpen_inter_preimage isOpen_ball

/-- Centered boxes.
Restrict an adapted chart so that both origins are available over the smaller disk. -/
theorem Window.around (A : Flow M) (p : M) : ∃ W : Window A, p ∈ W.core ∧ W.b p = 0 := by
  obtain ⟨_,_,_,_,_,hcharts⟩ := A.regular_boxes
  obtain ⟨_,b,hbox,hp,hz⟩ := hcharts p
  have hb := hbox.adapted
  have h₀ : (0:Coordinates) ∈ b.target := hz ▸ b.map_source hp
  obtain ⟨a,ha,hu⟩ := nhds_basis_closedBall.mem_iff.mp (b.open_target.mem_nhds h₀)
  obtain ⟨d,hd,hs⟩ := nhds_basis_closedBall.mem_iff.mp (lift_near hb h₀)
  let r := min a d / 2
  have hr : 0 < r := half_pos (lt_min ha hd)
  have hm : 2*r ≤ min a d := by unfold r; linarith
  refine ⟨⟨b,hb,r,hr,?_,?_⟩,⟨hp,?_⟩,hz⟩
  · exact (closedBall_subset_closedBall (hm.trans (min_le_left _ _))).trans hu
  · intro z h
    exact hs (closedBall_subset_closedBall (hm.trans (min_le_right _ _)) h)
  change b p ∈ ball 0 r
  rw [hz]
  exact mem_ball_self hr

end
end Flows.Anosov.Flow.Heights

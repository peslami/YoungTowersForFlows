module

public import Flows.Anosov.Plante.CircuitPlaque

/-! # Vanishing of circulation in the presence of local primitives -/

@[expose] public section
open Manifold Bundle Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Circulation.Form
variable {ω₀ : Form} {H : ℝ × ℝ → ℝ} {x x' y y' : ℝ} {I J : Set ℝ}

/-- Horizontal increment.
Integrate the derivative of the primitive at fixed stable coordinate. -/
theorem primitive_x (hh : ∀ t ∈ uIcc x x', HasFDerivAt H (ω₀.linear (t,y)) (t,y))
    (hi : IntervalIntegrable (fun t => ω₀.P t y) volume x x') :
    (∫ t in x..x', ω₀.P t y) = H (x',y) - H (x,y) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => H (t,y)) _ hi
  intro t ht
  have h := ((hh t ht).comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y)).hasDerivAt
  change HasDerivAt (fun t => H (t,y)) (ω₀.P t y * 1 + ω₀.Q t y * 0) t at h
  simpa using h

/-- Vertical increment.
Integrate the derivative of the primitive at fixed unstable coordinate. -/
theorem primitive_y (hh : ∀ t ∈ uIcc y y', HasFDerivAt H (ω₀.linear (x,t)) (x,t))
    (hi : IntervalIntegrable (ω₀.Q x) volume y y') :
    (∫ t in y..y', ω₀.Q x t) = H (x,y') - H (x,y) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => H (x,t)) _ hi
  intro t ht
  have h := ((hh t ht).comp t (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t)).hasDerivAt
  change HasDerivAt (fun t => H (x,t)) (ω₀.P x t * 0 + ω₀.Q x t * 1) t at h
  simpa using h

/-- Vanishing in one primitive domain.
Sum the four endpoint identities. -/
theorem Regular.primitive_zero (h : ω₀.Regular I J)
    (hx : x ∈ I) (hx' : x' ∈ I) (hy : y ∈ J) (hy' : y' ∈ J)
    (hh : ∀ z ∈ uIcc x x' ×ˢ uIcc y y', HasFDerivAt H (ω₀.linear z) z) :
    ω₀.time x x' y y' = 0 := by
  rw [time,primitive_x (fun t ht => hh (t,y) ⟨ht,left_mem_uIcc⟩) (h.horizontal x hx x' hx' y hy),
    primitive_y (fun t ht => hh (x',t) ⟨right_mem_uIcc,ht⟩) (h.vertical x' hx' y hy y' hy'),
    primitive_x (fun t ht => hh (t,y') ⟨ht,right_mem_uIcc⟩) (h.horizontal x hx x' hx' y' hy'),
    primitive_y (fun t ht => hh (x,t) ⟨left_mem_uIcc,ht⟩) (h.vertical x hx y hy y' hy')]
  ring

/-- Vanishing on the whole rectangle.
Start with local primitives and propagate along the two coordinate intervals. -/
theorem Regular.closed_of_primitive (h : ω₀.Regular I J)
    (hI : IsPreconnected I) (hJ : IsPreconnected J)
    (hl : ∀ z ∈ I ×ˢ J, ∃ f : ℝ × ℝ → ℝ, ∀ᶠ w in 𝓝 z, HasFDerivAt f (ω₀.linear w) w) :
    ω₀.Closed I J := by
  refine h.closed_of_local hI hJ ?_
  intro x hx y hy
  obtain ⟨f,hf⟩ := hl (x,y) ⟨hx,hy⟩
  obtain ⟨δ,hd,hs⟩ := Metric.mem_nhds_iff.mp hf
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hd)]
    with x' hx' h₁
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hd)]
    with y' hy' h₂
  apply h.primitive_zero (H := f) hx hx' hy hy'
  intro z hz
  apply hs
  rw [Metric.mem_ball,Prod.dist_eq]
  have h₃ := Real.dist_left_le_of_mem_uIcc hz.1
  have h₄ := Real.dist_left_le_of_mem_uIcc hz.2
  rw [dist_comm x,dist_comm x] at h₃
  rw [dist_comm y,dist_comm y] at h₄
  exact max_lt (h₃.trans_lt h₁) (h₄.trans_lt h₂)

end Flows.Anosov.Circulation.Form

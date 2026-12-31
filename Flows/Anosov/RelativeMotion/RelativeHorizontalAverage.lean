module

public import Flows.Anosov.RelativeMotion.RelativeTerminalBounds

/-! # Horizontal contribution to the derivative -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U : Box A} {C η x y u z h : ℝ} {J : Set ℝ}

/-- Convergence in the interval norm.
Use the same tolerance after scaling by the power of each interval length. -/
def PowerLimit (J : Set ℝ) (η : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[≠] (0:ℝ), PowerBound J η ε (fun y z => f h y z - g y z)

/-- Horizontal remainder.
Control the difference from the first order approximation. -/
theorem horizontal_error (hU : U ∈ s) (hf : Coefficients s (2*η) C)
    (hC : 0 ≤ C) (he : 0 < η) (hx : x ∈ labels U) (hu : u ∈ labels U)
    (hy : y ∈ labels U) (hz : z ∈ labels U) :
    |(∫ t in x..u, horizontal U t y - horizontal U t z) -
        (u-x)*(horizontal U x y - horizontal U x z)| ≤
      2*C*|u-x|^η*|z-y|^η*|u-x| := by
  have hi : IntervalIntegrable (fun t => horizontal U t y - horizontal U t z) volume x u :=
    ((sides U).horizontal _ hx _ hu _ hy).neg.sub ((sides U).horizontal _ hx _ hu _ hz).neg
  have ho : OrdConnected (labels U) := convex_iff_ordConnected.mp (convex_closedBall _ _)
  rw [← smul_eq_mul,← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub hi intervalIntegrable_const,← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have ht' := uIoc_subset_uIcc ht
  have h := cross_bound hC he (f := horizontal U)
    (fun _ ha _ hb => (hf _ hU _ ha _ hb).1) hx (ho.uIcc_subset hx hu ht') hy hz
  rw [Real.dist_eq,dist_comm y,Real.dist_eq] at h
  rw [Real.norm_eq_abs,show horizontal U t y - horizontal U t z -
    (horizontal U x y - horizontal U x z) =
      horizontal U t y - horizontal U x y - (horizontal U t z - horizontal U x z) by ring]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) (abs_sub_left_of_mem_uIcc ht') he.le)
      (by positivity)) (by positivity))

/-- Limit of the horizontal quotient.
Apply the remainder estimate uniformly in both stable labels. -/
theorem horizontal_limit (hU : U ∈ s) (hf : Coefficients s (2*η) C)
    (hC : 0 ≤ C) (he : 0 < η) (hx : x ∈ ball (0:ℝ) U.r) (hj : J ⊆ labels U) :
    PowerLimit J η (fun h y z => (∫ t in x..x+h, horizontal U t y - horizontal U t z) / h)
      (fun y z => horizontal U x y - horizontal U x z) := by
  intro ε hε
  have hb : ball (0:ℝ) U.r ⊆ labels U :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [U.pos]))
  have h₀ : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun h : ℝ => 2*C*|h|^η) (𝓝[≠] 0) (𝓝 0) := by
    have hs : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) :=
      by simpa using h₀.abs
    simpa using (hs.rpow_const_nhds_zero he).const_mul (2*C)
  have hu : Tendsto (fun h : ℝ => x+h) (𝓝[≠] 0) (𝓝 x) := by
    simpa using h₀.const_add x
  filter_upwards [ht.eventually (ge_mem_nhds hε),hu (isOpen_ball.mem_nhds hx),
    self_mem_nhdsWithin] with h hh hu hn y hy z hz
  have hn : h ≠ 0 := hn
  have h' := horizontal_error (u := x+h) hU hf hC he (hb hx) (hb hu) (hj hy) (hj hz)
  rw [add_sub_cancel_left] at h'
  dsimp only
  rw [div_sub' hn,abs_div,div_le_iff₀ (abs_pos.mpr hn)]
  exact h'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (by positivity)) (abs_nonneg _))

end Flows.Anosov.Relative

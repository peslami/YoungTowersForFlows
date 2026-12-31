module

public import Flows.Anosov.RelativeMotion.RelativeVerticalLimit

/-! # Integrating the vertical error in the stable coordinate -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {P : Parameters A} {x y l G : ℝ} {T : Chain A}
    {J : Set ℝ} {w : ℝ → ℝ} {j : ℕ → ℝ}

/-- Interior labels.
Place the smaller interval inside the full set of labels. -/
theorem inner_labels (U : Box A) : ball (0:ℝ) U.r ⊆ labels U :=
  ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [U.pos]))

/-- Integrated vertical limit.
Retain a power of the stable interval length in the error. -/
theorem ChainData.stable_integral (h : ChainData P U T x y J w j G l)
    (hs : Summable (fun i => P.q^i * j i)) (hx : x ∈ ball (0:ℝ) U.r)
    (hj : J ⊆ labels U) (ho : OrdConnected J) :
    PowerLimit J P.α
      (fun v z t => (∫ u in z..t, removed U w y x (x+v) u) / v)
      (fun z t => ∫ u in z..t, T.series w x y u) := by
  intro ε he
  have ht := Metric.tendstoUniformlyOn_iff.mp (h.vertical_limit hs)
    (ε/4) (by positivity)
  have hv : Tendsto (fun v : ℝ => x+v) (𝓝[≠] 0) (𝓝 x) := by
    have hn : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hn.const_add x
  filter_upwards [ht,hv (isOpen_ball.mem_nhds hx)] with v hh hu z hz t ht'
  have hm := ho.uIcc_subset hz ht'
  have hi : IntervalIntegrable (removed U w y x (x+v)) volume z t :=
    (((sides U).vertical _ (inner_labels U hu) _ (hj hz) _ (hj ht')).neg.sub
      ((sides U).vertical _ (inner_labels U hx) _ (hj hz) _ (hj ht')).neg).sub
      ((h.continuous.mono hm).intervalIntegrable.mul_const _)
  have hg := ((h.series_limit hs).2.mono hm).intervalIntegrable (μ := volume)
  dsimp only
  rw [← intervalIntegral.integral_div,← intervalIntegral.integral_sub (hi.div_const v) hg,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/4) ?_).trans ?_
  · intro u hu'
    rw [← dist_eq_norm,dist_comm]
    exact (hh u (hm (uIoc_subset_uIcc hu'))).le
  exact (mul_le_mul_of_nonneg_left
    (labels_power (hj hz) (hj ht') P.interval (P.smaller.trans P.unit).le)
    (by positivity : 0 ≤ ε/4)).trans_eq (by ring)

end Flows.Anosov.Relative

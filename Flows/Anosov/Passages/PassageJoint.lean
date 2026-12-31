module

public import Flows.Anosov.Passages.PassagePartial

/-! # Convergence of vertical difference quotients -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage.Mixed
variable {f : ℝ × ℝ → ℝ} {x y : ℝ}

/-- Neighborhood of a vertical segment.
Keep the segment in the neighborhood of both endpoints. -/
theorem segment_near {P : ℝ × ℝ → Prop} (hp : ∀ᶠ z in 𝓝 (x,y), P z) :
    ∀ᶠ w : ℝ × ℝ in 𝓝[>] y ×ˢ 𝓝 x, y < w.1 ∧ ∀ t ∈ Icc y w.1, P (w.2,t) := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hp
  have ht : Tendsto Prod.fst (𝓝[>] y ×ˢ 𝓝 x) (𝓝[>] y) := tendsto_fst
  have hu : Tendsto Prod.snd (𝓝[>] y ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  filter_upwards [ht.eventually self_mem_nhdsWithin,ht.eventually
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)),hu.eventually (ball_mem_nhds _ hr)]
    with w hw hv hz
  refine ⟨hw,?_⟩
  intro t h
  apply hs
  rw [mem_ball,Prod.dist_eq]
  refine max_lt hz ?_
  change dist t y < r
  change y < w.1 at hw
  have h' : dist w.1 y < r := hv
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h.1)]
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hw.le)] at h'
  exact (sub_le_sub_right h.2 _).trans_lt h'

/-- Joint convergence.
Apply the mean value theorem and continuity of the partial derivative. -/
theorem joint (hf : ContDiffAt ℝ 1 f (x,y)) :
    Tendsto (fun w : ℝ × ℝ => quotient f y w.1 w.2) (𝓝[>] y ×ˢ 𝓝 x) (𝓝 (dy f (x,y))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hh := (partials hf).2.2.2
  filter_upwards [segment_near ((hf.eventually (by simp)).and
    (hh.eventually (ball_mem_nhds _ he)))] with w hw
  have hd (t) (ht : t ∈ Icc y w.1) := (partials (hw.2 t ht).1).2.1
  obtain ⟨u,hu,he'⟩ := exists_hasDerivAt_eq_slope (fun t => f (w.2,t))
    (fun t => dy f (w.2,t)) hw.1 (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  rw [quotient,← he']
  exact (mem_ball.mp (hw.2 u (Ioo_subset_Icc_self hu)).2)

end Flows.Anosov.Passage.Mixed

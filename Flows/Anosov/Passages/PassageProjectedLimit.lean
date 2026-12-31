module

public import Flows.Anosov.Passages.PassageProjection

/-! # Derivative of the projected vertical tangent -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage.Mixed
variable {u v b : ℝ × ℝ → ℝ} {x y : ℝ}

/-- Local convergence of the projected derivatives.
Use joint convergence of vertical difference quotients. -/
theorem projected_uniform (hu : ContDiffAt ℝ 1 u (x,y)) (hb : ContDiffAt ℝ 1 b (x,y)) :
    TendstoUniformlyOnFilter (projectedDx u b y)
      (fun t => dy b (t,y)*dx u (t,y)-dx b (t,y)*dy u (t,y)) (𝓝[>] y) (𝓝 x) := by
  have h₁ : Tendsto Prod.fst (𝓝[>] y ×ˢ 𝓝 x) (𝓝 y) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have h₂ : Tendsto Prod.snd (𝓝[>] y ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have h₃ := h₂.prodMk_nhds (tendsto_const_nhds (x := y))
  have h₄ := h₂.prodMk_nhds h₁
  obtain ⟨_,_,hx,hy⟩ := partials hu
  obtain ⟨_,_,ha,hc⟩ := partials hb
  have ht := ((hc.tendsto.comp h₃).mul (hx.tendsto.comp h₃)).sub
    ((ha.tendsto.comp h₃).mul (hy.tendsto.comp h₃))
  have hs := ((joint hb).mul (hx.tendsto.comp h₄)).sub
    ((ha.tendsto.comp h₃).mul (joint hu))
  have he := ht.dist hs
  rw [dist_self] at he
  exact Metric.tendstoUniformlyOnFilter_iff.mpr fun ε hε => he.eventually (gt_mem_nhds hε)

/-- Differentiation of the projected tangent.
Pass the derivative through the limit of the projected quotients. -/
theorem projected_tangent (hu : ContDiffAt ℝ 1 u (x,y)) (hv : ContDiffAt ℝ 1 v (x,y))
    (hb : ContDiffAt ℝ 1 b (x,y)) (h : ∀ᶠ p in 𝓝 (x,y), dx v p = b p * dx u p) :
    HasDerivAt (fun t => dy v (t,y)-b (t,y)*dy u (t,y))
      (dy b (x,y)*dx u (x,y)-dx b (x,y)*dy u (x,y)) x := by
  apply hasDerivAt_of_tendstoUniformlyOnFilter (f := projected u v b y) (projected_uniform hu hb)
  · have hp := (hu.eventually (by simp)).and ((hv.eventually (by simp)).and
      ((hb.eventually (by simp)).and h))
    filter_upwards [segment_near hp] with w hw
    obtain ⟨hu,hv,hb,h⟩ := hw.2 _ (left_mem_Icc.mpr hw.1.le)
    obtain ⟨hu',hv',_,h'⟩ := hw.2 _ (right_mem_Icc.mpr hw.1.le)
    exact projected_deriv hu hu' hv hv' hb h h'
  have ht : Tendsto (fun t => (t,y)) (𝓝 x) (𝓝 (x,y)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (hu.eventually (by simp)),
    ht.eventually (hv.eventually (by simp))] with t hu' hv'
  exact projected_limit hu' hv' b

end Flows.Anosov.Passage.Mixed

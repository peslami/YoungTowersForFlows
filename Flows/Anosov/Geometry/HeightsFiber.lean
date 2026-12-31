module

public import Flows.Anosov.Plante.PlanteMetric

/-! # Control of a tangent neighborhood -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.Heights
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

set_option backward.isDefEq.respectTransparency false in
/-- Small tangent vectors.
Use a local trivialization to compare Riemannian norms near the zero section. -/
theorem small_vectors (x : M) (U : Set (TangentBundle I₃ M))
    (h : letI := A.smooth; U ∈ 𝓝 (⟨x,0⟩ : TangentBundle I₃ M)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I₃ y,
      A.len y v < r → (⟨y,v⟩ : TangentBundle I₃ M) ∈ U := by
  let := A.smooth
  let := A.metric
  obtain ⟨g,hg,he⟩ := A.regular.exists_contMDiff
  have : IsContinuousRiemannianBundle Space (fun y : M => TangentSpace I₃ y) :=
    ⟨g,hg.continuous,he⟩
  let e := trivializationAt Space (TangentSpace I₃) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  let z : TangentBundle I₃ M := ⟨x,0⟩
  have hz : z ∈ e.source := e.mem_source.mpr hx
  have hu := e.toOpenPartialHomeomorph.continuousAt_symm
    (e.toOpenPartialHomeomorph.map_source hz)
  unfold ContinuousAt at hu
  rw [e.toOpenPartialHomeomorph.left_inv hz] at hu
  have hn := hu h
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨K,hK,hc⟩ := eventually_norm_trivializationAt_lt Space
    (fun y : M => TangentSpace I₃ y) x
  refine ⟨ε/K,by positivity,?_⟩
  filter_upwards [e.open_baseSet.mem_nhds hx,hc,ball_mem_nhds x hε] with y hy hk hy'
  intro v hv
  have hyz : (⟨y,v⟩ : TangentBundle I₃ M) ∈ e.source := e.mem_source.mpr hy
  have hq : e ⟨y,v⟩ ∈ ball (e z) ε := by
    rw [mem_ball,Prod.dist_eq,e.coe_fst hyz,e.coe_fst hz]
    refine max_lt hy' ?_
    dsimp only [z]
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy,
      ← e.continuousLinearMapAt_apply_of_mem ℝ hx,map_zero,dist_zero_right]
    refine ((e.continuousLinearMapAt ℝ y).le_opNorm v).trans_lt ?_
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk.le (norm_nonneg v))
      ((lt_div_iff₀' hK).mp hv)
  have h' : e.toOpenPartialHomeomorph.symm (e ⟨y,v⟩) ∈ U := hb hq
  rwa [e.symm_apply_apply hyz] at h'

end Flows.Anosov.Flow.Heights

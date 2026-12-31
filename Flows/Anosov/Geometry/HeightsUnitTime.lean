module

public import Flows.Anosov.Geometry.HeightsNear
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! # Lipschitz bounds for the time maps -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology ENNReal NNReal
noncomputable section
namespace Flows.Anosov.Flow.Heights
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Local bound at fixed time.
Apply the local Lipschitz estimate to the spatial map. -/
theorem map_bound (t : ℝ) (x : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : M × M in 𝓝 (x,x),
      dist (A.act t y.1) (A.act t y.2) ≤ C * dist y.1 y.2 := by
  let := A.smooth
  let := A.metric
  let := A.distance
  let f := fun w : TangentBundle I₃ M => A.len (A.act t w.1) (A.push t w.1 w.2)
  have hc : ContinuousAt f ⟨x,0⟩ :=
    A.len_continuous ((A.spatial t x).continuousAt_tangentMap (by decide))
  obtain ⟨K,hK,h⟩ := scale A x f
    (by intro y; simp [f,len]) (by
      intro y s hs v
      simp only [f,map_smul,A.len_smul,abs_of_pos hs]) hc
  exact ⟨2*K,by positivity,near (E := Space) A hK.le
    (Eventually.of_forall fun y => (A.spatial t y).of_le (by decide)) h⟩

/-- Global bound at fixed time.
Use compactness of the manifold. -/
theorem fixed_time (t : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x y, dist (A.act t x) (A.act t y) ≤ K * dist x y := by
  let := A.compact
  have h : LocallyLipschitzOn univ (A.act t) := by
    intro x _
    obtain ⟨C,hC,h⟩ := map_bound A t x
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
    refine ⟨⟨C,hC.le⟩,ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr),?_⟩
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro y hy z hz
    exact @hb (y,z) (mem_ball.mpr (max_lt hy hz))
  obtain ⟨K,hK⟩ := h.exists_lipschitzOnWith_of_compact isCompact_univ
  refine ⟨max 1 K,le_max_left _ _,fun x y => ?_⟩
  exact (lipschitzOnWith_iff_dist_le_mul.mp hK x trivial y trivial).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

end Flows.Anosov.Flow.Heights

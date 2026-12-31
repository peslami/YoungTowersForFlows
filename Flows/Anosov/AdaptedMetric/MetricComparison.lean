module

public import Flows.Anosov.AdaptedMetric.AppendixAveragedBundle
public import Flows.Anosov.Geometry.ChartPatches

/-! # Comparison of tangent lengths in continuous metrics -/

@[expose] public section
open Manifold Bundle Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M]
local notation "TM" => (fun x : M => TangentSpace I₃ x)

/-- The fiber norm is indexed by the chosen metric
so that different norms can occur in the same inequality. -/
def lengthIn (g : RiemannianBundle TM) (x : M) (v : TangentSpace I₃ x) :=
  letI := g
  ‖v‖

omit [IsManifold I₃ 1 M] in
theorem lengthIn_nonneg (g : RiemannianBundle TM) (x : M) (v : TangentSpace I₃ x) :
    0 ≤ lengthIn g x v := by
  let := g
  exact norm_nonneg _

/-- The same trivialization compares metric lengths
with model lengths in both directions near its base point. -/
theorem lengthIn_local (g : RiemannianBundle TM)
    (hg : letI := g; IsContinuousRiemannianBundle Space TM) (x : M) :
    let e := trivializationAt Space TM x
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I₃ y,
      ‖e.continuousLinearMapAt ℝ y v‖ ≤ C * lengthIn g y v ∧
      lengthIn g y v ≤ C * ‖e.continuousLinearMapAt ℝ y v‖ := by
  let := g
  let : IsContinuousRiemannianBundle Space TM := hg
  let e := trivializationAt Space TM x
  obtain ⟨C,hC,h⟩ := eventually_norm_trivializationAt_lt Space TM x
  obtain ⟨D,hD,h'⟩ := eventually_norm_symmL_trivializationAt_lt Space TM x
  refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h,h',e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)]
    with y hy hy' he v
  constructor
  · exact ((e.continuousLinearMapAt ℝ y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hy.le.trans (le_max_left _ _)) (norm_nonneg _))
  have H := (e.symmL ℝ y).le_opNorm (e.continuousLinearMapAt ℝ y v)
  rw [e.symmL_continuousLinearMapAt he] at H
  exact H.trans (mul_le_mul_of_nonneg_right (hy'.le.trans (le_max_right _ _)) (norm_nonneg _))

/-- A single comparison constant works at every
point and for every tangent vector, including zero. -/
theorem lengthIn_le [CompactSpace M] (g h : RiemannianBundle TM)
    (hg : letI := g; IsContinuousRiemannianBundle Space TM)
    (hh : letI := h; IsContinuousRiemannianBundle Space TM) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y, ∀ v : TangentSpace I₃ y,
      lengthIn g y v ≤ C * lengthIn h y v := by
  have H : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ _ in 𝓝 (0:ℝ), ∀ y ∈ (univ : Set M),
      ∀ v : TangentSpace I₃ y, lengthIn g y v ≤ C * lengthIn h y v := by
    apply Charts.uniform isCompact_univ
    · exact fun _ _ h' _ _ p v => (p v).trans
        (mul_le_mul_of_nonneg_right h' (lengthIn_nonneg _ _ _))
    intro x _
    obtain ⟨C,hC,hg'⟩ := lengthIn_local g hg x
    obtain ⟨D,_,hh'⟩ := lengthIn_local h hh x
    refine ⟨C*D,?_⟩
    filter_upwards [tendsto_snd.eventually hg',tendsto_snd.eventually hh'] with z hy hy' v
    rw [mul_assoc]
    exact (hy v).2.trans (mul_le_mul_of_nonneg_left (hy' v).1 hC.le)
  obtain ⟨C,hC,h⟩ := H
  exact ⟨C,hC,fun y => h.self_of_nhds y (mem_univ y)⟩

end Flows.Anosov.Equilibrium
end

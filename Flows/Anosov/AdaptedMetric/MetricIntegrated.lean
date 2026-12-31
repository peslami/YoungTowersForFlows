module

public import Flows.Anosov.AdaptedMetric.MetricTime

/-! # Integration of the tangent energy and its derivative -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Smoothing
open Flows.Anosov.Equilibrium
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
local notation "TM" => (fun x : M => TangentSpace I₃ x)
local notation "T" => TangentBundle I₃ M

open MeasureTheory
variable [IsManifold I₃ ∞ M]

local instance : CompactSpace (unitVectors A) :=
  isCompact_iff_compactSpace.mp (compact_units A)

/-- The pair for a fixed pullback records the
ambient energy and the derivative on the same unit vector. -/
def values : C(ℝ × ↥(unitVectors A), ℝ × ℝ) :=
  ⟨fun p => (A.tangentEnergy p.2.val.1 p.2.val.2 p.1, initial A (lift A p.2.val p.1)), by
    have hc : Continuous (fun p : ℝ × ↥(unitVectors A) => (p.1,p.2.val)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    exact (A.energy_continuous.comp hc).prodMk
      ((initial_continuous A).comp (A.tangent_action_continuous.comp hc))⟩

/-- Evaluate the two components of the time integral.
For the second component only the endpoint energies remain. -/
theorem integral_values (r : ℝ) (z : unitVectors A) :
    (∫ t in -r..r, (values A).curry t) z =
      (A.averagedEnergy r z.val.1 z.val.2,
       A.tangentEnergy z.val.1 z.val.2 r - A.tangentEnergy z.val.1 z.val.2 (-r)) := by
  let F := (values A).curry
  let L := ContinuousMap.evalCLM ℝ z (M := ℝ × ℝ)
  have hi := F.continuous.intervalIntegrable (μ := volume) (-r) r
  have hc : Continuous (fun t => L (F t)) := L.continuous.comp F.continuous
  have hj := hc.intervalIntegrable (μ := volume) (-r) r
  change L (∫ t in -r..r, F t) = _
  rw [← L.intervalIntegral_comp_comm hi]
  apply Prod.ext
  · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hj).symm
  · refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hj).symm.trans ?_
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => energy_time A z.val t)
      (hc.snd.intervalIntegrable _ _)

/-- Uniform simultaneous approximation of the window
reduces to uniform approximation of each fixed pullback. -/
theorem integrated (h : ∀ t, (values A).curry t ∈ (realizable A).topologicalClosure)
    (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Forms M, smooth A q ∧ ∀ z ∈ unitVectors A,
      |square q z - A.averagedEnergy r z.1 z.2| < ε ∧
      ∃ d : ℝ, HasDerivAt (along A q z) d 0 ∧
        |d - (A.tangentEnergy z.1 z.2 r - A.tangentEnergy z.1 z.2 (-r))| < ε := by
  let f := ∫ t in -r..r, (values A).curry t
  have hf : f ∈ closure ((realizable A : Set C(↥(unitVectors A), ℝ × ℝ))) :=
    integral_closed _ (values A).curry.continuous h _ _
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hf ε hε
  obtain ⟨q,hq,hg'⟩ := hg
  refine ⟨q,hq,fun z hz => ?_⟩
  let w : unitVectors A := ⟨z,hz⟩
  have he : dist (g w) (f w) < ε :=
    (ContinuousMap.dist_apply_le_dist w).trans_lt ((dist_comm g f).trans_lt hd)
  rw [show f w = _ from integral_values A r w, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
    max_lt_iff] at he
  exact ⟨by rw [(hg' w).1]; exact he.1,_,(hg' w).2,he.2⟩

end Flows.Anosov.Smoothing
end

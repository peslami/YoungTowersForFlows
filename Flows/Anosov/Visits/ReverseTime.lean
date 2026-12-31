module

public import Flows.Anosov.Records.RecordsMeanDivergence
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! # The reversed Anosov flow -/

@[expose] public section
open Set MeasureTheory Manifold Bundle
open scoped ContDiff
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
local notation "I₃" => 𝓘(ℝ, Space)

/-- Reversed trajectory.
Differentiate after negating time. -/
theorem backward_curve (x : M) :
    IsMIntegralCurve (fun t => A.act (-t) x) (fun y => -A.X y) := by
  intro t
  have hd : HasFDerivAt (fun s : ℝ => -s) (-(1:ℝ →L[ℝ] ℝ)) t :=
    (hasFDerivAt_id t).neg
  have hh := (A.trajectories x (-t)).comp t hd.hasMFDerivAt
  have he : ((1:ℝ →L[ℝ] ℝ).smulRight (A.X (A.act (-t) x))).comp (-(1:ℝ →L[ℝ] ℝ)) =
      (1:ℝ →L[ℝ] ℝ).smulRight (-A.X (A.act (-t) x)) := by
    apply ContinuousLinearMap.ext
    intro s
    simp
  erw [he] at hh
  exact hh

/-- Reversed flow.
Interchange the stable and unstable subbundles and negate the generator. -/
def backward : Flow M := by
  let := A.smooth
  let := A.metric
  let := A.regular
  let := A.distance
  refine {
    compact := A.compact
    connected := A.connected
    smooth := A.smooth
    metric := A.metric
    regular := A.regular
    distance := A.distance
    act t := A.act (-t)
    zero x := by simp [A.zero]
    add s t x := by rw [A.add,neg_add]
    joint := A.joint.comp (continuous_fst.neg.prodMk continuous_snd)
    spatial t := A.spatial (-t)
    X x := -A.X x
    generator := A.generator.neg_section
    trajectories := A.backward_curve
    nonzero x := neg_ne_zero.mpr (A.nonzero x)
    stable := A.unstable
    unstable := A.stable
    stable_line := A.unstable_line
    unstable_line := A.stable_line
    splitting := ?_
    invariant := fun t x v => (A.invariant (-t) x v).symm
    hyperbolic := ?_ }
  · intro x
    have hs : Submodule.span ℝ {-A.X x} = Submodule.span ℝ {A.X x} := by
      rw [le_antisymm_iff,Submodule.span_singleton_le_iff_mem,Submodule.span_singleton_le_iff_mem]
      constructor
      · exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
      have h := Submodule.neg_mem (Submodule.span ℝ {-A.X x})
        (Submodule.mem_span_singleton_self _)
      rw [neg_neg] at h
      exact h
    rw [hs,← A.splitting x]
    ac_rfl
  obtain ⟨C,c,hC,hc,h⟩ := A.hyperbolic
  refine ⟨C,c,hC,hc,fun t ht x => ?_⟩
  obtain ⟨hs,hu⟩ := h t ht x
  refine ⟨hu,?_⟩
  rw [neg_neg]
  exact hs

/-- Reversed action.
Express the new action in the original time coordinate. -/
@[simp] theorem backward_act (t : ℝ) : A.backward.act t = A.act (-t) := rfl

variable {A} in
/-- Topological mixing under reversal.
Interchange the two open sets. -/
theorem TopMixing.backward (ht : A.TopMixing) : A.backward.TopMixing := by
  intro U V hU hu hV hv
  obtain ⟨T,hT⟩ := ht V U hV hv hU hu
  refine ⟨T,fun t h => ?_⟩
  obtain ⟨x,hx,hy⟩ := hT t h
  exact ⟨A.act t x,hy,by simpa only [backward_act,A.add,neg_add_cancel,A.zero] using hx⟩

end Flows.Anosov.Flow
end

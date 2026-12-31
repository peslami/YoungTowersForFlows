module

public import Flows.Anosov.AdaptedMetric.MetricApproximation
public import Flows.Anosov.AdaptedMetric.MetricAtlas

/-! # Smooth contraction on both invariant lines -/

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

open Flows.Anosov.Flow Flow.Normal Charts
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
local notation "Iᵖ" => 𝓘(ℝ, Coordinates × Coordinates)
variable {b : Chart M}
open Flow.Plante.ClockAtlas
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] matrixNorm matrixSpace matrixDerivative
variable {η : M → ℝ} {F : Coordinates → LocalForm}

variable [IsManifold I₃ ∞ M]

/-- At a fixed time the matrix of the actual pullback
reproduces both components of the weighted pair. -/
theorem weighted_field (hb : full b) (t : ℝ) (he : ContMDiff I₃ I₁ ∞ η)
    (hs : tsupport η ⊆ b.source) (z : unitVectors A) :
    weighted A t η he z = readField A b η (coefficients A b t) z.val := by
  have he' : ContMDiff I₃ I₁ 1 η := he.of_le (by simp)
  let F := coefficients A b t
  have h (w : T) : (readField A b η F w).1 = η w.1 * A.tangentEnergy w.1 w.2 t := by
    by_cases hw : w.1 ∈ b.source
    · exact congrArg (η w.1 * ·) (coefficients_energy A hb.three t w hw)
    have hh : w.1 ∉ tsupport η := fun hy => hw (hs hy)
    have hz := (notMem_tsupport_iff_eventuallyEq.mp hh).eq_of_nhds
    simp [readField,readPair,hz]
  refine Prod.ext (h z.val).symm ?_
  have h₁ := (rate_deriv A he' z.val.1).mul
    ((energy_time A z.val t).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add t) (add_zero t).symm)
  simp only [Function.comp_def,A.zero,add_zero,mul_one] at h₁
  have h₂ := field_curve A hb he' hs (coefficients_regular A hb.three t) z.val
  apply h₁.unique
  apply h₂.congr_of_eventuallyEq
  filter_upwards with s
  rw [h]
  change η (A.act s z.val.1) * A.tangentEnergy z.val.1 z.val.2 (t+s) =
    η (A.act s z.val.1) * A.tangentEnergy (A.act s z.val.1) (A.push s z.val.1 z.val.2) t
  rw [A.energy_add]

/-- A single chart neighborhood permits every
fixed pullback and every weight supported on that neighborhood. -/
theorem local_pullbacks (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ (t : ℝ) (η : M → ℝ) (hη : ContMDiff I₃ I₁ ∞ η),
        tsupport η ⊆ U → weighted A t η hη ∈ (realizable A).topologicalClosure := by
  obtain ⟨b,hx,hb⟩ := full_chart x
  obtain ⟨U,ho,hu,hs,h⟩ := approximate_field A hb hx
  exact ⟨U,ho,hu,fun t η he hw =>
    h _ (coefficients_regular A hb.three t) η he hw _ (weighted_field A hb t he (hw.trans hs))⟩

end Flows.Anosov.Smoothing

namespace Flows.Anosov.Smoothing

/-- For Lemma A.1. The original smooth ambient distance and generator
have a smooth auxiliary metric for both all-time contraction estimates. -/
theorem flow_metric {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M) :
    FlowMetric A := by
  let := A.smooth
  exact Smoothing.contraction_of_local A (Smoothing.local_pullbacks A)

end Flows.Anosov.Smoothing
end

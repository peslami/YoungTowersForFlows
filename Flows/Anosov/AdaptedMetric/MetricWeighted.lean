module

public import Flows.Anosov.AdaptedMetric.MetricIntegrated
public import Flows.Anosov.Plante.PlanteWeights

/-! # Weighted tangent energies and their time derivatives -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Smoothing
open Flow.Plante.ClockAtlas
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
variable [IsManifold I₃ ∞ M]

/-- Value and flow derivative of a weighted pullback
on the original unit tangent bundle. -/
def weighted (t : ℝ) (η : M → ℝ) (hη : ContMDiff I₃ I₁ ∞ η) :
    C(↥(unitVectors A), ℝ × ℝ) :=
  ⟨fun z => (η z.val.1 * A.tangentEnergy z.val.1 z.val.2 t,
    rate A η z.val.1 * A.tangentEnergy z.val.1 z.val.2 t +
      η z.val.1 * initial A (lift A z.val t)), by
    have hp : Continuous (fun z : unitVectors A => z.val.1) :=
      (FiberBundle.continuous_proj Space (fun x : M => TangentSpace I₃ x)).comp continuous_subtype_val
    have hc := (values A).continuous.comp
      (show Continuous (fun z : unitVectors A => (t,z)) from continuous_const.prodMk continuous_id)
    have h := hη.continuous.comp hp
    have h' := (rate_continuous A (hη.of_le (by simp))).comp hp
    exact (h.mul hc.fst).prodMk ((h'.mul hc.fst).add (h.mul hc.snd))⟩

end Flows.Anosov.Smoothing

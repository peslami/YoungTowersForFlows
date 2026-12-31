module

public import Flows.Anosov.AdaptedMetric.MetricLift

/-! # Time derivative of transported energy -/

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

/-- The derivative at time zero in the ambient metric. -/
def initial (z : T) := deriv (A.tangentEnergy z.1 z.2) 0

/-- The coordinate formula for every initial tangent vector. -/
theorem initial_local (hb : Smooth b) {z : T} (hz : z.1 ∈ b.source) :
    initial A z = energyRate A b (localPoint b z) :=
  (energy_derivative A hb hz z.2).deriv

/-- The derivative at zero is continuous on the total space. -/
theorem initial_continuous :
    letI := A.smooth
    Continuous (initial A) := by
  let := A.smooth
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨b,hz,hb⟩ := full_chart z.1
  have hp := b.map_source hz
  have he := chart_energy_regular A hb.three (z := localPoint b z) hp
  have hv := velocity_regular A hb.three hp
  have hr : ContDiffAt ℝ 1 (energyRate A b) (localPoint b z) :=
    (he.fderiv_right (m := 1) le_rfl).clm_apply
      (((hv.of_le (by decide)).comp (localPoint b z) contDiffAt_fst).prodMk
        (((hv.fderiv_right le_rfl).comp (localPoint b z) contDiffAt_fst).clm_apply contDiffAt_snd))
  apply (hr.continuousAt.comp (local_smooth hb hz).continuousAt).congr
  filter_upwards [(FiberBundle.continuous_proj Space TM).continuousAt
    (b.open_source.mem_nhds hz)] with w hw
  exact (initial_local A hb.three (z := w) hw).symm

/-- The derivative at a general time is obtained by
evaluating the same function at the transported vector. -/
theorem energy_time (z : T) (t : ℝ) :
    HasDerivAt (A.tangentEnergy z.1 z.2) (initial A (lift A z t)) t := by
  let := A.smooth
  let w := lift A z t
  obtain ⟨b,hw,hb⟩ := full_chart w.1
  have h : HasDerivAt (A.tangentEnergy w.1 w.2) (initial A w) 0 := by
    rw [initial_local A hb.three hw]
    exact energy_derivative A hb.three hw w.2
  have ht := (hasDerivAt_id' t).sub_const t
  have hv := (h.comp_of_eq t ht (sub_self t).symm)
  simp only [mul_one,Function.comp_def] at hv
  apply hv.congr_of_eventuallyEq
  filter_upwards with s
  change A.tangentEnergy z.1 z.2 s = A.tangentEnergy (A.act t z.1) (A.push t z.1 z.2) (s-t)
  rw [A.energy_add,sub_add_cancel]

end Flows.Anosov.Smoothing
end

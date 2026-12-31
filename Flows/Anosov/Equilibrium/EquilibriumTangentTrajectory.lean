module

public import Flows.Anosov.Equilibrium.EquilibriumChartEnergy
public import Flows.Anosov.Geometry.DiskTrajectory

/-! # First variation of the local flow -/

@[expose] public section
open Set Manifold Filter Bundle MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Flows.Anosov.Flow.Normal
open Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
local notation "Iᵖ" => 𝓘(ℝ, Coordinates × Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {p : M} {x : Coordinates} {t : ℝ}

open LocalFlow

/-- Spatial variation.
Differentiate the trajectory with respect to its starting point. -/
theorem spatial_variation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {g : E → ℝ → E} {U V : Set E} {T K α : ℝ}
    {W : E → ℝ → E →L[ℝ] E} {x : E} (h : Tube f g U V T K α)
    (hw : Linearized f g U T W) (hx : x ∈ U) (ht : t ∈ Ioo (-T) T) :
    fderiv ℝ (fun y => g y t) x = W x t := by
  have hi := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x)
  have hj := (h.joint hw hx ht).comp x hi
  refine hj.fderiv.trans ?_
  ext v
  simp [LocalFlow.total]

/-- Tangent trajectory.
Identify the derivative in time of the transported vector. -/
theorem tangent_trajectory (A : Flow M) (hb : Smooth b) (hx : x ∈ b.target)
    (v : Coordinates) :
    HasDerivAt (fun t => (trajectory A b x t,fderiv ℝ (fun y => trajectory A b y t) x v))
      (velocity A b x,fderiv ℝ (velocity A b) x v) 0 := by
  obtain ⟨U,V,T,K,hu,h⟩ := (trajectories A hb hx).tube
    (HolderDerivative.of_two zero_le_one le_rfl (velocity_regular A hb hx)) zero_lt_one
  obtain ⟨W,hw⟩ := h.linearize
  have hn := Icc_mem_nhds (neg_lt_zero.mpr h.time) h.time
  have h₁ := (h.curve x hu 0 (mem_of_mem_nhds hn)).hasDerivAt hn
  have h₂ := ((hw x hu).2 0 (mem_of_mem_nhds hn)).1.hasDerivAt hn
  have h₃ := h₂.clm_apply (hasDerivAt_const (0:ℝ) v)
  rw [h.start x hu] at h₁ h₃
  rw [(hw x hu).1,ContinuousLinearMap.comp_id, map_zero,add_zero] at h₃
  refine (h₁.prodMk h₃).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr h.time) h.time] with t ht
  rw [spatial_variation h hw hu ht]

end Flows.Anosov.Flow.Normal

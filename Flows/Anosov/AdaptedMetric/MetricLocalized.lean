module

public import Flows.Anosov.AdaptedMetric.MetricContinuity

/-! # Local symmetric forms with smooth diagonal -/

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

/-- Symmetrize each matrix before pulling it back by
the differential of the chart. -/
def localized (b : Chart M) (η : M → ℝ) (F : Coordinates → LocalForm) : Forms M :=
  fun x =>
    let c := F (b x)
    let L : TangentSpace I₃ x →L[ℝ] Coordinates := coords b x
    (η x / 2) • (c + c.flip).bilinearComp L L

theorem local_apply (b : Chart M) (η : M → ℝ) (F : Coordinates → LocalForm)
    (x : M) (v w : TangentSpace I₃ x) :
    localized b η F x v w = η x / 2 * (F (b x) (coords b x v) (coords b x w) +
      F (b x) (coords b x w) (coords b x v)) := rfl

theorem local_diagonal (b : Chart M) (η : M → ℝ) (F : Coordinates → LocalForm)
    (z : T) : square (localized b η F) z = (readField A b η F z).1 := by
  rw [square,local_apply]
  simp only [readField,readPair,data,localPoint]
  ring

/-- Vanishing off the support gives smoothness
across the boundary of the chart. -/
theorem local_regular (hb : full b) (he : ContMDiff I₃ I₁ ∞ η)
    (hs : tsupport η ⊆ b.source) (hf : ContDiff ℝ ∞ F) : smooth A (localized b η F) := by
  let := A.smooth
  refine ⟨fun x v w => ?_,fun z => ?_⟩
  · rw [local_apply,local_apply,add_comm]
  by_cases hz : z.1 ∈ tsupport η
  · have hc : ContDiff ℝ ∞ (fun p : Coordinates × Coordinates => F p.1 p.2 p.2) :=
      ((hf.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd
    have hv := hc.contMDiff.contMDiffAt.comp z (local_smooth hb (hs hz))
    have hw : ContMDiffAt (I₃).tangent I₁ ∞ (fun p : T => η p.1) z :=
      (he _).comp z (contMDiffAt_proj TM)
    have hm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1*p.2) := contDiff_fst.mul contDiff_snd
    apply (hm.contMDiff.contMDiffAt.comp z (hw.prodMk_space hv)).congr_of_eventuallyEq
    exact Eventually.of_forall (local_diagonal A b η F)
  · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(FiberBundle.continuous_proj Space TM).continuousAt
      ((isClosed_tsupport η).isOpen_compl.mem_nhds hz)] with w hw
    rw [local_diagonal,readField,pair_zero A b (he.of_le (by simp)) hw]
    rfl

end Flows.Anosov.Smoothing
end

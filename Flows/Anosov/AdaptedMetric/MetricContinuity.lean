module

public import Flows.Anosov.AdaptedMetric.MetricDerivative

/-! # Continuity at the boundary of the weight support -/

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

/-- Off the support both terms of the weighted pair vanish. -/
theorem pair_zero (b : Chart M) (he : ContMDiff I₃ I₁ 1 η) {z : T}
    (hz : z.1 ∉ tsupport η) (d : Data) : readPair A b η d z = 0 := by
  have h : η =ᶠ[𝓝 z.1] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
  have ht : ContinuousAt (fun t => A.act t z.1) 0 :=
    (A.joint.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hw : (fun t => η (A.act t z.1)) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
    filter_upwards [ht (show ∀ᶠ y in 𝓝 (A.act 0 z.1), η y = 0 by rw [A.zero]; exact h)]
      with t hh
    exact hh
  have hr := (rate_deriv A he z.1).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hw)
  simp [readPair,h.eq_of_nhds,hr]

/-- The velocity coordinates vary continuously. -/
theorem speed_continuous [IsManifold I₃ ∞ M] (hb : full b) {z : T}
    (hz : z.1 ∈ b.source) : ContinuousAt (localSpeed A b) z := by
  have h := (local_smooth hb hz).continuousAt
  have hv := velocity_regular A hb.three (b.map_source hz)
  exact (hv.continuousAt.comp (f := fun v : T => (localPoint b v).1) (x := z) h.fst).prodMk
    (((hv.continuousAt_fderiv (by decide)).comp (f := fun v : T => (localPoint b v).1) (x := z) h.fst).clm_apply h.snd)

/-- Joint continuity in the point, vector, matrix and first derivative. -/
theorem pair_continuous [IsManifold I₃ ∞ M] (hb : full b)
    (he : ContMDiff I₃ I₁ 1 η) (hs : tsupport η ⊆ b.source) :
    Continuous (Function.uncurry (readPair A b η)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨d,z⟩
  have hp : ContinuousAt (fun p : Data × T => p.2.1) (d,z) :=
    ((FiberBundle.continuous_proj Space TM).comp continuous_snd).continuousAt
  by_cases hz : z.1 ∈ tsupport η
  · have hv := (local_smooth hb (hs hz)).continuousAt.snd.comp (f := Prod.snd) (x := (d,z)) continuousAt_snd
    have hw := (speed_continuous A hb (hs hz)).comp (f := Prod.snd) (x := (d,z)) continuousAt_snd
    have hn := he.continuous.continuousAt.comp hp
    have hr := (rate_continuous A he).continuousAt.comp hp
    have hc : ContinuousAt (fun p : Data × T => p.1) (d,z) := continuousAt_fst
    have hh := (hc.fst.clm_apply hv).clm_apply hv
    exact (hn.mul hh).prodMk ((hr.mul hh).add (hn.mul
      (((((hc.snd.clm_apply hw.fst).clm_apply hv).clm_apply hv).add
        ((hc.fst.clm_apply hw.snd).clm_apply hv)).add ((hc.fst.clm_apply hv).clm_apply hw.snd))))
  · apply (continuousAt_const (y := (0 : ℝ × ℝ))).congr
    filter_upwards [hp (isClosed_tsupport η |>.isOpen_compl |>.mem_nhds hz)] with p hw
    exact (pair_zero A b he (z := p.2) hw p.1).symm

end Flows.Anosov.Smoothing
end

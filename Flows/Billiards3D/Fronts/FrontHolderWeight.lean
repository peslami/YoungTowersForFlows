import Flows.Billiards3D.Fronts.FrontHolderScale
import Flows.Billiards3D.Fronts.FrontGrowth

/-! # Measured weights on a single wave front -/

open Billiard3D MeasureTheory Set Filter Metric Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion FlightLayer
variable {T : Table} {h : T.FiniteHorizon} {d g : Phase T → ℝ} {δ α L : ℝ}

variable {P : Params} {ℓ : StdPair} {f : E3 × E3 → ℝ} {K N A c t : ℝ}

/-- Restriction to the actual front.
Only the values of f on the graph enter the estimate. -/
theorem Starts.weight (hs : Starts T P ℓ)
    (hf : HolderControl (fun x : ℓ.leaf => f x) P.γ N) :
    ℓ.meas univ = 1 ∧ AEStronglyMeasurable f ℓ.meas ∧ ∀ᵐ x ∂ℓ.meas, |f x| ≤ N := by
  have he := hs.pre.std.toIsGenStdPair
  have hm : MeasurableSet ℓ.leaf :=
    he.graph.isOpen.measurableSet.image_of_continuousOn_injOn
      (he.graph.continuousOn_phase.mono subset_closure) ℓ.phase_injective.injOn
  have hc : ContinuousOn f ℓ.leaf :=
    continuousOn_iff_continuous_domRestrict.mpr (hf.continuous P.γ_pos)
  refine ⟨?_,?_,?_⟩
  · rw [StdPair.meas,Measure.map_apply_of_aemeasurable he.aemeasurable_phase MeasurableSet.univ,
      preimage_univ]
    exact he.chartMeas_univ
  · have ha := hc.aestronglyMeasurable (μ := ℓ.meas) hm
    rwa [Measure.restrict_eq_self_of_ae_mem he.ae_leaf] at ha
  filter_upwards [he.ae_leaf] with x hx
  simpa using hf.bound ⟨x,hx⟩

/-- Observation at elapsed time t. -/
def observeAt (h : T.FiniteHorizon) (t : ℝ) (x : E3 × E3) :=
  (flow h).act t (project h x)

/-- Uniform flow test estimate for single fronts.
The constants precede the front, the weight and the time. -/
def FrontTests (h : T.FiniteHorizon) (P : Params) (K A c : ℝ) :=
  ∀ ℓ : StdPair, Starts T P ℓ → Lip K ℓ →
    ∀ (f : E3 × E3 → ℝ) (N : ℝ), HolderControl (fun x : ℓ.leaf => f x) P.γ N →
      ∀ t : ℝ, 0 ≤ t → TestBound h ℓ.meas (observeAt h t) f
        (N * (A*(1+ℓ.bdry)*exp (-c*t)))

end Flows.Billiards3D.Front

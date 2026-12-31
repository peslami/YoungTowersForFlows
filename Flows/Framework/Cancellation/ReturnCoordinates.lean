module

public import Flows.Framework.Cancellation.StableTransfer

/-! # Comparing the two height conventions under returns -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
open ProbabilityTheory

/-- Zero returns.
The conditional past measure is normalized at every future. -/
theorem transfer_zero (v : X → ℝ → ℝ) : V.stableTransfer 0 v = v := by
  funext x s
  let _ : IsFiniteMeasure (V.E.K x) := ⟨by rw [V.E.normalized]; exact ENNReal.one_lt_top⟩
  simp [stableTransfer,stableMean,stableReturn,preceding,elapsed,integral_const,
    Measure.real,V.E.normalized]

/-- Additional return in stable heights.
Read the most recent symbol first. -/
theorem stableReturn_succ (T : YoungStructure ψ X Y ι) (n : ℕ) (z : (X × (ℕ → ι)) × ℝ) :
    stableReturn T (n+1) z = stableReturn T n (stableReturn T 1 z) := by
  simp only [stableReturn,preceding,elapsed,iterate_succ_apply,iterate_zero_apply,add_zero,add_assoc]

/-- Full averaging respects null sets.
Changing coordinates preserves the joint product measure. -/
theorem fullAverage_congr (he : uncurry U =ᵐ[V.E.m.prod volume] uncurry W) :
    uncurry (V.fullAverage U) =ᵐ[T.ν.prod volume] uncurry (V.fullAverage W) :=
  V.stableMean_congr (V.stable_coordinates_preserve.quasiMeasurePreserving.ae_eq_comp he)

/-- Changing coordinates across returns.
On the full set of coded pasts the elapsed unstable time
and the two endpoint shifts give exactly the elapsed stable time. -/
theorem coordinates_transport (U : X × (ℕ → ι) → ℝ → ℝ) (n : ℕ) :
    uncurry (V.stableCoordinates (V.transported U n)) =ᵐ[V.E.m.prod volume]
      uncurry (V.stableCoordinates U) ∘ stableReturn T n := by
  have hp : MeasurePreserving Prod.snd V.E.m V.E.m.snd := ⟨measurable_snd,rfl⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (hp.quasiMeasurePreserving.ae V.full)] with z hz
  simp only [uncurry,comp_apply,stableCoordinates,stableReturn,transported,
    V.preceding_eq n z.1 hz]
  congr 1
  ring

/-- Stable input transported in unstable heights.
Starting at a stable profile, change origin, transport and
average. This gives the transfer at the same return depth. -/
theorem fullAverage_transport (v : X → ℝ → ℝ) (n : ℕ) :
    uncurry (V.fullAverage (V.transported (V.atUnstable v) n)) =ᵐ[T.ν.prod volume]
      uncurry (V.stableTransfer n v) := by
  apply V.stableMean_congr
  refine (V.coordinates_transport (V.atUnstable v) n).trans ?_
  exact Eventually.of_forall fun p => by
    simp only [comp_apply,uncurry,stableCoordinates,atUnstable,add_sub_cancel_right]

end
end Flows.Framework.YoungStructure.Realization

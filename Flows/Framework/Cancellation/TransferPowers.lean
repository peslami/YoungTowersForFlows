module

public import Flows.Framework.Cancellation.StableAbsorption

/-! # Powers of the stable transfer operator -/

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

/-- A further inverse return.
The preceding stable times add in the order of the inverse itinerary. -/
theorem stablePull_succ (T : YoungStructure ψ X Y ι) (U : X × (ℕ → ι) → ℝ → ℝ) (n : ℕ) :
    stablePull T (n+1) U = stablePull T 1 (stablePull T n U) := by
  funext p s
  simp only [stablePull,Function.curry,uncurry,comp_apply,stableReturn_succ T n]

/-- Transfer recursion.
For the profile lifted from the future coordinate, take the full
average after n returns inside the last application of transfer. -/
theorem transfer_succ (hm : Measurable (uncurry v))
    (hi : Integrable (fun p => uncurry v p ^ 2) (T.ν.prod volume)) (n : ℕ) :
    uncurry (V.stableTransfer (n+1) v) =ᵐ[T.ν.prod volume]
      uncurry (V.stableTransfer 1 (V.stableTransfer n v)) := by
  have hp := V.return_projection n
  have he := V.stableMean_one (U := stablePull T n (fun p => v p.1))
    (hm.comp hp.measurable) (preserved_square hp hi).1
  rw [← stablePull_succ] at he
  exact he

/-- Transfer powers.
All equalities hold for the product of the future marginal
and Lebesgue measure, so transfer can be iterated on representatives. -/
theorem transfer_power (hm : Measurable (uncurry v))
    (hi : Integrable (fun p => uncurry v p ^ 2) (T.ν.prod volume)) (n : ℕ) :
    uncurry (V.stableTransfer n v) =ᵐ[T.ν.prod volume]
      uncurry ((V.stableTransfer 1)^[n] v) := by
  induction n with
  | zero => rw [V.transfer_zero,iterate_zero_apply]
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (V.transfer_succ hm hi n).trans (V.transfer_congr ih 1)

/-- Absorption at arbitrary depth.
For a profile depending on both coordinates the initial past
can be averaged before the stable transfer is applied. -/
theorem stableMean_pull (hm : Measurable (uncurry U))
    (hi : Integrable (fun z => uncurry U z ^ 2) (V.E.m.prod volume)) (n : ℕ) :
    uncurry (V.stableMean (stablePull T n U)) =ᵐ[T.ν.prod volume]
      uncurry (V.stableTransfer n (V.stableMean U)) := by
  induction n with
  | zero =>
    have hz : stablePull T 0 U = U := by
      funext p s
      simp [stablePull,stableReturn,preceding,elapsed]
    rw [hz,V.transfer_zero]
  | succ n ih =>
    have hp := V.stableReturn_preserves n
    have he := V.stableMean_one (U := stablePull T n U) (hm.comp hp.measurable)
      (preserved_square hp hi).1
    rw [stablePull_succ]
    exact he.trans ((V.transfer_congr ih 1).trans
      (V.transfer_succ (V.measurable_stableMean hm) (V.stableMean_square hm hi).1 n).symm)

/-- Full average after unstable transport.
Convert the clocks at the endpoints of the entire return block. -/
theorem fullAverage_returns (hm : Measurable (uncurry U))
    (hi : Integrable (fun z => uncurry U z ^ 2) (V.E.m.prod volume)) (n : ℕ) :
    uncurry (V.fullAverage (V.transported U n)) =ᵐ[T.ν.prod volume]
      uncurry (V.stableTransfer n (V.fullAverage U)) := by
  have hp := V.stable_coordinates_preserve
  have he := V.stableMean_pull (U := V.stableCoordinates U) (hm.comp hp.measurable)
    (preserved_square hp hi).1 n
  exact (V.stableMean_congr (U := V.stableCoordinates (V.transported U n))
    (W := stablePull T n (V.stableCoordinates U)) (V.coordinates_transport U n)).trans he

end
end Flows.Framework.YoungStructure.Realization

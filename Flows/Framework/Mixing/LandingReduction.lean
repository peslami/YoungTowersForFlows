module

public import Flows.Framework.Plaques.DensityProfiles
public import Flows.Framework.Mixing.InvariantProfiles

/-! # The landing criterion from the regular plaque estimate -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
universe v
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y : Type*} {ι : Type v} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)
open scoped ENNReal
noncomputable section
local notation "Z" => (X × (ℕ → ι)) × ℝ
open NaturalExtension
variable {f : M → ℝ} {K α L A : ℝ}

/-- Landing criterion from plaque decay.
Use the density representation at exponent one to recover the
invariant mean with labels in the universe of the strip alphabet. -/
theorem landing_of_plaque_rate (ht : T.ExponentialTail) {σ : SignedMeasure M}
    (hp : ∀ α R : ℝ, 0 < α → α ≤ 1 → 1 ≤ R →
      ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ LipschitzPlaqueRate T V.phaseMeasure α R P d) :
    Lands.{v} T σ ↔ Equidistributes ψ V.phaseMeasure σ := by
  let _ := V.finite_labels ht
  have hz := T.distortion.exponent
  obtain ⟨C,c,J,_,hc,_,h⟩ := V.unstable_representations ht
    (show 0 < T.ζ*1/2 by positivity) (by simp)
  obtain ⟨_,_,hd⟩ := V.density_bounds zero_lt_one le_rfl h
  exact landing_of_density_bounds V hd hc hp

end
end Realization
end YoungStructure
end Flows.Framework

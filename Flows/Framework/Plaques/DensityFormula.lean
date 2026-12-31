module

public import Flows.Framework.Plaques.LevelIntegrals

/-! # Representation of a density by delayed plaque observations -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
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
local notation "B" => ℕ × (ℕ → ι)
variable {g : M → ℝ}

/-- Density formula. For a bounded Borel test
and arbitrary real time, the series converges and the normalized
label integral equals the phase integral. -/
theorem density_formula (ht : T.ExponentialTail) (h : V.UnstableRegular f K α)
    (hk : 0 < K) (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) (t : ℝ) :
    let u := (V.levelFamily h hk).delayed ψ T.u T.ν t g
    let S := ∫ b, u b ∂Measure.count.prod V.E.m.snd
    HasSum (fun i : ℕ => ∫ y in {y | (i:ℝ) < V.previousTime y}, u (i,y) ∂V.E.m.snd) S ∧
    (∫ b, u b ∂V.labels) = (∫ x, T.B.timeS x ∂T.ν)⁻¹ * S ∧
    (∫ p, f p * g (ψ.act t p) ∂V.phaseMeasure) = (∫ x, T.B.timeS x ∂T.ν)⁻¹ * S := by
  have hz := V.inactive_delayed h hk g t
  obtain ⟨hi,he⟩ := V.label_integral (V.level_integrable ht h hk hg hb t) hz
  obtain ⟨hs,ho⟩ := V.label_orders hi hz
  refine ⟨hs,he,?_⟩
  rw [V.unstable_correlation (V.phase_product h hk hg hb t),ho]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun y => (V.level_series h hk hg hb y t).tsum_eq.symm)

/-- Regularity on active labels.
The exceptional pasts are null for the entire product and hence
also after restriction to active labels and normalization. -/
theorem label_regular {U : ProfileFamily B X Y}
    (h : ∀ᵐ y ∂V.E.m.snd, ∀ i : ℕ, (U.profile (i,y)).Regular K α 2) :
    ∀ᵐ b ∂V.labels, (U.profile b).Regular K α 2 := by
  apply Measure.smul_absolutelyContinuous.ae_le
  apply ae_restrict_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with b hb
  exact hb b.1

end
end Realization
end YoungStructure
end Flows.Framework

module

public import Flows.Framework.Plaques.ShiftedMeasure

/-! # The phase measure in unstable coordinates -/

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

/-- Unstable suspension measure.
Restrict to the preceding interval and normalize by the stable mean. -/
def unstableMeasure : Measure Z :=
  (ENNReal.ofReal (∫ x, T.B.timeS x ∂T.ν))⁻¹ •
    (V.E.m.prod volume).restrict V.previousRegion

/-- Unstable projection. Unfold the tower using
one preceding interval and translate the height on each fiber. -/
theorem unstable_projection :
    MeasurePreserving (uncurry (orbit ψ T.u V.π)) V.unstableMeasure V.phaseMeasure := by
  have hu := measurable_orbit ψ T.unstable_origin V.measurable
  have hs : MeasurePreserving (uncurry (orbit ψ T.b V.π)) V.towerMeasure V.phaseMeasure :=
    ⟨measurable_orbit ψ T.stable_origin V.measurable,rfl⟩
  refine ⟨hu,Measure.ext_of_lintegral _ fun k hk => ?_⟩
  let f := V.previousRegion.indicator (k ∘ uncurry (orbit ψ T.u V.π))
  have hf : Measurable f := (hk.comp hu).indicator V.measurable_previousRegion
  have he := V.unfolding (hf.comp V.translate_preserves.measurable)
  rw [lintegral_map hk hu,← hs.lintegral_comp hk,
    ← lintegral_congr_ae (V.select_origin k),unstableMeasure,lintegral_smul_measure,
    smul_eq_mul]
  refine Eq.trans ?_ he.symm
  congr 1
  exact (lintegral_indicator V.measurable_previousRegion _).symm.trans
    (V.translate_preserves.lintegral_comp hf).symm

/-- Unstable tower mass. The phase measure
has mass one and the projection is defined on the entire tower. -/
theorem unstable_mass : V.unstableMeasure univ = 1 := by
  have h := V.phase_invariant.1
  rw [← V.unstable_projection.map_eq,Measure.map_apply V.unstable_projection.measurable
    MeasurableSet.univ,preimage_univ] at h
  exact h

end
end Realization
end YoungStructure
end Flows.Framework

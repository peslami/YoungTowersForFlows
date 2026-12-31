module

public import Flows.Framework.Towers.Realization

/-! # Independence of the tower measure from the realization

Cylinder masses determine the symbolic measure, and uniqueness of the
stable limit identifies the two projections almost everywhere. Restricting
and normalizing the product with time preserves this agreement.
-/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.YoungStructure.Realization
open Tower NaturalExtension
variable {ι X Y M : Type*} [MeasurableSpace ι] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MetricSpace M] [MeasurableSpace M]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι} (V W : T.Realization)

/-- Same base measure. Apply uniqueness of the
cylinder construction with the alphabet of the given structure. -/
theorem base_eq : V.E.m = W.E.m := by
  let _ := T.countable
  let _ := T.symbols
  let _ := T.alphabet
  exact V.E.unique_measure W.E

/-- Same projection. Intersect the two domains of
convergence and take the limit from the same initial point. -/
theorem projection_eq : V.π =ᵐ[V.E.m.snd] W.π := by
  have hw := W.full
  rw [← V.base_eq W] at hw
  filter_upwards [V.full,hw] with a hv ha
  exact tendsto_nhds_unique (V.limit a hv T.start) (W.limit a ha T.start)

/-- For Lemma 2.5. Same geometric marginal. Null sets in the
symbolic past have no effect on the pushforward. -/
theorem stable_eq : V.stableMeasure = W.stableMeasure := by
  rw [stableMeasure,stableMeasure,Measure.map_congr (V.projection_eq W),V.base_eq W]

/-- Same tower measure. The original stable roof
depends only on the given structure. -/
theorem tower_eq : V.towerMeasure = W.towerMeasure := by
  rw [towerMeasure,towerMeasure,V.base_eq W]

/-- Same phase measure. The projections agree for
every elapsed time above almost every base point. -/
theorem phase_eq : V.phaseMeasure = W.phaseMeasure := by
  have hs : MeasurePreserving Prod.snd V.E.m V.E.m.snd := ⟨measurable_snd,rfl⟩
  have ha : V.towerMeasure ≪ V.E.m.prod (volume : Measure ℝ) :=
    Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le
      Measure.restrict_le_self)
  have he : uncurry (orbit ψ T.b V.π) =ᵐ[V.towerMeasure] uncurry (orbit ψ T.b W.π) := by
    filter_upwards [ha.ae_le (Measure.quasiMeasurePreserving_fst.ae
      (hs.quasiMeasurePreserving.ae (V.projection_eq W)))] with p hp
    simp only [uncurry,orbit,hp]
  change V.towerMeasure.map _ = W.towerMeasure.map _
  rw [Measure.map_congr he,V.tower_eq W]

end Flows.Framework.YoungStructure.Realization

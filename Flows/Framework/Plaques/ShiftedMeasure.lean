module

public import Flows.Framework.Plaques.OriginPhase

/-! # Change from stable to unstable height -/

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

/-- Height translation.
Keep both base coordinates fixed and add the shift at their origin. -/
def translateHeight (z : Z) : Z := (z.1,V.unstableHeight z)

/-- Translation preserves the full measure.
On each fiber the translation preserves Lebesgue measure. -/
theorem translate_preserves :
    MeasurePreserving V.translateHeight (V.E.m.prod volume) (V.E.m.prod volume) := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  exact (MeasurePreserving.id V.E.m).skew_product
    (g := fun p t => t + T.B.shift p.1 (V.π p.2))
    (measurable_snd.add (T.shift.comp ((measurable_fst.comp measurable_fst).prodMk
      (V.measurable.comp (measurable_snd.comp measurable_fst)))))
    (Eventually.of_forall fun p => (measurePreserving_add_right volume _).map_eq)

/-- Phase in unstable coordinates.
The positive sign of the shift follows from the stable origin relation. -/
theorem translated_phase (z : Z) :
    uncurry (orbit ψ T.u V.π) (V.translateHeight z) = uncurry (orbit ψ T.b V.π) z := by
  simp only [uncurry,translateHeight,unstableHeight,orbit,ψ.add,T.origin]

/-- Selecting one origin. The sum of a phase
observable restricted to the preceding interval has one contributing index. -/
theorem select_origin (k : M → ℝ≥0∞) :
    ∀ᵐ z ∂V.towerMeasure, (∑' i : ℤ, V.previousRegion.indicator
      (k ∘ uncurry (orbit ψ T.u V.π)) (V.translateHeight (V.D.atOrigin i z))) =
        k (uncurry (orbit ψ T.b V.π) z) := by
  filter_upwards [V.unique_interval,V.origin_phase] with z hz hp
  obtain ⟨i,hi,hu⟩ := hz 0
  simp only [sub_zero] at hi hu
  rw [tsum_eq_single i]
  · rw [indicator_of_mem (show V.translateHeight (V.D.atOrigin i z) ∈ V.previousRegion from hi),
      comp_apply,V.translated_phase,hp]
  exact fun j hj => indicator_of_notMem
    (show V.translateHeight (V.D.atOrigin j z) ∉ V.previousRegion from fun h => hj (hu j h)) _

end
end Realization
end YoungStructure
end Flows.Framework

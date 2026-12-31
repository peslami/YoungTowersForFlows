module

public import Flows.Framework.ReturnMaps.ItineraryBorel
public import Flows.Framework.ReturnMaps.MapShift

/-! # Coding the future by its departure labels

Injectivity follows if common future cylinders shrink in the
original coordinate. Once it is known, the inverse branches can
be recovered from the single-label operation on itineraries.
-/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
open Tower Past
variable {S X ι M : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S}
namespace MapSection
variable {D : MapSection P X ι} {C α : ℝ}

/-- Future itinerary. The first symbol records
the departure at the point itself. -/
def labels (D : MapSection P X ι) (x : X) (n : ℕ) : ι := D.label (D.F^[n] x)

/-- Measurable itinerary. All positive iterates of
the future map are defined on the given coordinate. -/
theorem measurable_labels (D : MapSection P X ι) : Measurable D.labels :=
  Measurable.of_eval fun n => D.symbol.comp (D.future.iterate n)

/-- Separation in the original plaque. A common
cylinder bound tending to zero separates any two distinct futures. -/
theorem labels_injective [MetricSpace X] (D : MapSection P X ι)
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (nhds 0))
    (hb : ∀ x y n, D.common x y n → dist x y ≤ δ n) :
    Injective D.labels := by
  intro x y h
  exact dist_le_zero.mp (ge_of_tendsto hd
    (Eventually.of_forall fun n => hb x y n (fun j _ => congrFun h j)))

/-- Inverse word of length one. Prepending a symbol
describes the entire itinerary after taking an inverse branch. -/
theorem labels_pre (D : MapSection P X ι) (i : ι) (x : X) :
    D.labels (D.pre i x) = prepend i (D.labels x) := by
  funext n
  cases n with
  | zero => exact D.inside i x
  | succ n => simp only [labels,iterate_succ_apply,D.right,prepend]

/-- Recovery of a departure. The strip label
and the future after the return determine the current future. -/
theorem pre_left (hi : Injective D.labels) (x : X) : D.pre (D.label x) (D.F x) = x := by
  apply hi
  rw [D.labels_pre]
  funext n
  cases n <;> rfl

/-- Borel inverse branch. The inverse of the
itinerary map is used only on its image. -/
theorem measurable_pre [StandardBorelSpace X] [Countable ι]
    [MeasurableSingletonClass ι] (hi : Injective D.labels) (i : ι) :
    Measurable (D.pre i) := by
  apply (D.measurable_labels.measurableEmbedding hi).measurable_comp_iff.mp
  have he : D.labels ∘ D.pre i = prepend i ∘ D.labels := funext (D.labels_pre i)
  rw [he]
  apply Measurable.of_eval
  rintro (_ | n)
  · exact measurable_const
  · exact (measurable_pi_apply n).comp D.measurable_labels

end MapSection
end Flows.Framework

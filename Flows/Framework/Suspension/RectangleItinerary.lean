module

public import Flows.Framework.Suspension.RectangleInverse
public import Flows.Framework.Suspension.InvariantPasts

/-! # The itinerary of a rectangle point

The first label records the previous departure. Under the forward
return it becomes the current label. Uniqueness of the invariant
measure identifies the joint measure of future and past.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.RectangleLaw
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}
    {R : X × Y → X × Y} {μ : Measure X} {ν : Measure Y} {m : Measure (X × Y)}
    {H : X × Y → ℝ} (D : RectangleLaw B F A R μ ν m H)

open Past

/-- Past itinerary. The inverse map is iterated
once before recording the first label. -/
def itinerary (S : X × Y → X × Y) (l : X → ι) (p : X × Y) (n : ℕ) : ι :=
  l (S^[n+1] p).1

variable [MeasurableSpace ι] {S : X × Y → X × Y} {l : X → ι}

/-- Measurable itinerary. The coordinate maps are
compositions of measurable maps. -/
theorem measurable_itinerary (hs : Measurable S) (hl : Measurable l) :
    Measurable (itinerary S l) := by
  exact Measurable.of_eval fun n => hl.comp (measurable_fst.comp (hs.iterate (n+1)))

variable [Countable ι]
include D

omit [MeasurableSpace ι] in
/-- Intertwining. Only one application of the
inverse identity is needed to shift the entire sequence. -/
theorem prepend_itinerary (hl : ∀ᵐ p ∂m, S (R p) = p) (l : X → ι) :
    ∀ᵐ p ∂m, ((R p).1,itinerary S l (R p)) =
      forward F l (p.1,itinerary S l p) := by
  filter_upwards [hl,D.factor] with p hp hf
  refine Prod.ext hf ?_
  funext n
  change l (S^[n+1] (R p)).1 = prepend (l p.1) (itinerary S l p) n
  rw [iterate_succ_apply,hp]
  cases n <;> rfl

variable [MetricSpace X] [MeasurableSingletonClass ι] [Nonempty ι]
    {q : ι → X → ℝ} {ζ : ℝ}

/-- Joint itinerary measure. The symbolic measure
is determined by its invariant forward return and future marginal.
In particular it agrees on all prescribed past cylinders. -/
theorem itinerary_measure [IsFiniteMeasure m] (E : NaturalExtension B q F A μ ζ)
    (hs : Measurable S) (hl : ∀ᵐ p ∂m, S (R p) = p) :
    MeasurePreserving (fun p => (p.1,itinerary S E.label p)) m E.m := by
  let T := fun p : X × Y => (p.1,itinerary S E.label p)
  have ht : Measurable T := measurable_fst.prodMk (measurable_itinerary hs E.measurable_label)
  have hm : MeasurePreserving T m (m.map T) := ⟨ht,rfl⟩
  have hf := measurable_forward D.future E.measurable_label
  have he : MeasurePreserving (forward F E.label) (m.map T) (m.map T) := by
    refine ⟨hf,?_⟩
    rw [Measure.map_map hf ht]
    exact ((hm.comp D.invariant).congr (hf.comp ht) (D.prepend_itinerary hl E.label)).map_eq
  have ha : (m.map T).fst = E.m.fst := by
    rw [E.marginal,Measure.fst,Measure.map_map measurable_fst ht]
    exact D.fst.map_eq
  exact ⟨ht,invariant_unique he E.preserves ha D.future E.measurable_label⟩

end Flows.Framework.RectangleLaw

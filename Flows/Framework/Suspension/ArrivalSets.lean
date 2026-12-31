module

public import Flows.Framework.Suspension.RectangleLaw

/-! # Recognition of a return strip by its past image

Invariance transfers coverage to the Borel arrival cores. Pairwise
null intersections then identify each core with the full branch
image up to a null set.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.RectangleLaw
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}
    {R : X × Y → X × Y} {μ : Measure X} {ν : Measure Y} {m : Measure (X × Y)}
    {H : X × Y → ℝ} (D : RectangleLaw B F A R μ ν m H)
include D
variable [Countable ι]

/-- Unique arrival label. Outside the intersections
the arrival coordinate determines the label whenever it belongs to
a branch image. -/
theorem unique_image (i : ι) :
    ∀ᵐ y ∂ν, ∀ j, y ∈ range (B.stable i) → y ∈ range (B.stable j) → i = j := by
  apply ae_all_iff.mpr
  intro j
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ _ => h
  apply ae_iff.mpr
  refine measure_mono_null ?_ (D.separate h)
  intro y hy
  by_contra hn
  exact hy fun a b => (hn ⟨a,b⟩).elim

/-- Core recognition. Membership in the arrival
core after one return agrees with membership in the departure strip. -/
theorem recognize (i : ι) {W : Set Y} (hw : W ⊆ range (B.stable i))
    (hc : ∀ᵐ y ∂ν, B.stable i y ∈ W) :
    ∀ᵐ p ∂m, (R p).2 ∈ W ↔ p.1 ∈ A i := by
  filter_upwards [D.fst.quasiMeasurePreserving.ae D.cover,
    D.snd.quasiMeasurePreserving.ae hc,
    (D.snd.comp D.invariant).quasiMeasurePreserving.ae (D.unique_image i),
    ae_all_iff.mpr D.branch] with p hp h hu hb
  constructor
  · intro hW
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    have he : i = j := hu j (hw hW) ⟨p.2,congrArg Prod.snd (hb j hj).symm⟩
    rwa [he]
  · intro hi
    rw [hb i hi]
    exact h

variable [SFinite ν] [StandardBorelSpace Y]

/-- Measurable representatives. The Borel cores
cover the past coordinate up to a null set and represent the full
images for integration against the past marginal. -/
theorem arrivals : ∃ W : ι → Set Y, (∀ i, MeasurableSet (W i)) ∧
    (∀ i, W i =ᵐ[ν] range (B.stable i)) ∧
    (∀ i, ∀ᵐ p ∂m, (R p).2 ∈ W i ↔ p.1 ∈ A i) := by
  choose W hm hw hc using D.core
  have hr := fun i => D.recognize i (hw i) (hc i)
  have ha : ∀ᵐ y ∂ν, y ∈ ⋃ i, W i := by
    have h := D.snd.comp D.invariant
    rw [← h.map_eq,ae_map_iff (p := fun y => y ∈ ⋃ i, W i) h.measurable.aemeasurable (MeasurableSet.iUnion hm)]
    filter_upwards [D.fst.quasiMeasurePreserving.ae D.cover,ae_all_iff.mpr hr] with p hp hh
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨i,(hh i).mpr hi⟩
  refine ⟨W,hm,fun i => ?_,hr⟩
  filter_upwards [ha,D.unique_image i] with y hy hu
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  exact ⟨fun h => hw i h,fun h => (hu j h (hw j hj)).symm ▸ hj⟩

end Flows.Framework.RectangleLaw

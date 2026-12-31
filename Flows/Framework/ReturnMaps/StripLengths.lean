module

public import Flows.Framework.Sections.SectionReturn

/-! # Compatibility of section lengths on intersecting strips

A single return length on futures must take the same value on both
descriptions of an intersection. First returns ensure this even at
individual intersection points. For general returns on strips with
null intersections one can remove the intersections explicitly.
-/

@[expose] public section
open MeasureTheory Set Function
open scoped Classical
namespace Flows.Framework.ReturnChart
variable {X Y ι S : Type*} {A : ι → Set X} {k : ι → ℕ}

/-- Uniqueness of a first return. Two first positive
return lengths at the same point must coincide. -/
theorem first_unique {f : S → S} {s : Set S} {x : S} {m n : ℕ}
    (hm : IsLeast {j : ℕ | 0 < j ∧ f^[j] x ∈ s} m)
    (hn : IsLeast {j : ℕ | 0 < j ∧ f^[j] x ∈ s} n) : m = n := hm.unique hn

/-- Agreement on overlaps. Fix the past at the
reference point and apply uniqueness to the same section point. -/
theorem first_agree (f : S → S) (p : X × Y → S) (y : Y)
    (h : ∀ i x, x ∈ A i → ∀ v, IsLeast
      {j : ℕ | 0 < j ∧ f^[j] (p (x,v)) ∈ range p} (k i)) :
    ∀ i j x, x ∈ A i → x ∈ A j → k i = k j :=
  fun i j x hi hj => first_unique (h i x hi y) (h j x hj y)

variable [MeasurableSpace X] [Countable ι]

/-- Single measurable index. Pointwise compatibility
is necessary and sufficient for one measurable function with all
the prescribed strip values. Uncovered futures may be assigned zero. -/
theorem index_iff (ha : ∀ i, MeasurableSet (A i)) :
    (∃ n : X → ℕ, Measurable n ∧ ∀ i x, x ∈ A i → n x = k i) ↔
      ∀ i j x, x ∈ A i → x ∈ A j → k i = k j := by
  constructor
  · rintro ⟨n,_,hn⟩ i j x hi hj
    exact (hn i x hi).symm.trans (hn j x hj)
  intro h
  let P (x : X) (m : ℕ) := (∃ i, x ∈ A i ∧ m = k i) ∨ x ∉ ⋃ i, A i
  have he (x : X) : ∃ m, P x m := by
    by_cases hx : x ∈ ⋃ i, A i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ⟨k i,.inl ⟨i,hi,rfl⟩⟩
    exact ⟨0,.inr hx⟩
  have hm (m : ℕ) : MeasurableSet {x | P x m} := by
    change MeasurableSet ({x | ∃ i, x ∈ A i ∧ m = k i} ∪ (⋃ i, A i)ᶜ)
    apply MeasurableSet.union _ (MeasurableSet.iUnion ha).compl
    simp only [ofPred_exists]
    apply MeasurableSet.iUnion
    intro i
    by_cases ht : m = k i
    · simpa [ht] using ha i
    · simp [ht]
  refine ⟨fun x => Nat.find (he x),measurable_find he hm,fun i x hx => ?_⟩
  obtain ⟨j,hj,hk⟩ := (Nat.find_spec (he x)).resolve_right
    (not_not.mpr (mem_iUnion.mpr ⟨i,hx⟩))
  exact hk.trans (h j i x hj hx)

/-- Restriction to unambiguous departures. Pairwise
null intersections allow a common measurable index after restriction.
The exceptional set is independent of the return length. -/
theorem index_off_overlaps (ha : ∀ i, MeasurableSet (A i)) {ν : Measure X}
    (hd : Pairwise (Function.onFun (AEDisjoint ν) A)) (k : ι → ℕ) :
    ∃ N : Set X, MeasurableSet N ∧ ν N = 0 ∧
      ∃ n : X → ℕ, Measurable n ∧ ∀ i x, x ∈ A i \ N → n x = k i := by
  let N := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), A i ∩ A j
  have hm : MeasurableSet N := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => (ha i).inter (ha j)
  have hn : ν N = 0 := measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun h => hd h
  refine ⟨N,hm,hn,(index_iff (fun i => (ha i).diff hm)).mpr ?_⟩
  intro i j x hi hj
  have he : i = j := by_contra fun h => hi.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr
    ⟨j,mem_iUnion.mpr ⟨h,hi.1,hj.1⟩⟩⟩)
  rw [he]

end Flows.Framework.ReturnChart

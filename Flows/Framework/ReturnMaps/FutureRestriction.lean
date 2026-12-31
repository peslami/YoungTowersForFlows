module

public import Flows.Framework.ReturnMaps.InfiniteFutures

/-! # Full branches on the infinite future domain -/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*} [MeasurableSpace X] {B : BranchData X Y ι}
    {F : X → X} {A : ι → Set X} {μ : Measure X} {q : ι → X → ℝ}

namespace futures
omit [MeasurableSpace X]

/-- Restricted return. Removing the initial
departure preserves every subsequent test. -/
def shift (x : futures F A) : futures F A :=
  ⟨F x,fun n => x.property (n+1)⟩

/-- Departure label. Select a strip at the
current future. Uniqueness will only be used on retained futures. -/
noncomputable def label (x : futures F A) : ι :=
  (mem_iUnion.mp (x.property 0)).choose

/-- Departure membership. The selected strip
contains the given future. -/
theorem inside (x : futures F A) : x.val ∈ A (label x) :=
  (mem_iUnion.mp (x.property 0)).choose_spec

/-- Unique departure. This pointwise
condition on retained futures distinguishes the boundary issue
from disjointness up to null sets. -/
def UniqueStrip (F : X → X) (A : ι → Set X) : Prop :=
  ∀ x ∈ futures F A, ∀ i j, x ∈ A i → x ∈ A j → i = j

/-- Label fibers. Under uniqueness the fibers are
exactly the original strips restricted to the future domain. -/
theorem fiber (h : UniqueStrip F A) (i : ι) :
    {x : futures F A | label x = i} = Subtype.val ⁻¹' A i := by
  ext x
  exact ⟨fun he => (show label x = i from he) ▸ inside x,
    fun hx => h x x.property _ _ (inside x) hx⟩

end futures
namespace ReferenceLaw
variable (g : ReferenceLaw B q F A μ)

/-- Restricted inverse. The initial test
holds on the inverse branch. All later tests hold at arrival. -/
def preFuture (i : ι) (x : futures F A) : futures F A :=
  ⟨B.inverse i x,by
    rintro (_ | n)
    · exact mem_iUnion.mpr ⟨i,g.inside i x⟩
    · rw [iterate_succ_apply,g.right]
      exact x.property n⟩

include g in
/-- Restricted bijection. The inverse branch
parametrizes the entire retained part of the strip. -/
theorem bijective_future (i : ι) :
    BijOn (futures.shift (F := F) (A := A)) (Subtype.val ⁻¹' A i) univ := by
  refine ⟨mapsTo_univ _ _,?_,?_⟩
  · intro x hx y hy he
    exact Subtype.ext ((g.left i x hx).symm.trans
      ((congrArg (B.inverse i) (congrArg Subtype.val he)).trans (g.left i y hy)))
  · intro x _
    exact ⟨g.preFuture i x,g.inside i x,Subtype.ext (g.right i x)⟩

include g in
/-- Measurable labels. Each fiber is measurable
and the alphabet is countable. -/
theorem future_label [Countable ι] [MeasurableSpace ι] (h : futures.UniqueStrip F A) :
    Measurable (futures.label (F := F) (A := A)) := by
  intro s _
  have he : (futures.label (F := F) (A := A)) ⁻¹' s =
      ⋃ i : s, {x : futures F A | futures.label x = i.val} := by
    ext x
    exact ⟨fun hx => mem_iUnion.mpr ⟨⟨_,hx⟩,rfl⟩,fun hx => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      change futures.label x ∈ s
      exact (show futures.label x = i.val from hi).symm ▸ i.property⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => (futures.fiber h i.val).symm ▸
    measurable_subtype_coe (g.sets i.val)

end ReferenceLaw
end Flows.Framework

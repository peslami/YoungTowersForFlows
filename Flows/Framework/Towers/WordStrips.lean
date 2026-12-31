module

public import Flows.Framework.Towers.YoungStructure
public import Flows.Framework.Towers.CountAgreement
public import Flows.Framework.Towers.GroupedTimes

/-! # Departure strips for words

The first letter records the last departure. Thus adding a letter
at the front imposes one more condition at the end of the orbit.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}

/-- Word strip. The empty word imposes no
condition on the future. -/
def wordStrip (F : X → X) (A : ι → Set X) : List ι → Set X
  | [] => univ
  | i :: w => (F^[w.length] ⁻¹' A i) ∩ wordStrip F A w

namespace StripLaw
variable [MeasurableSpace X] {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}
    {q : ι → X → ℝ} {μ : Measure X} (g : StripLaw B q F A μ)
include g

/-- Borel strips. The additional condition is a
preimage under a measurable iterate. -/
theorem word_set (w : List ι) : MeasurableSet (wordStrip F A w) := by
  induction w with
  | nil => exact MeasurableSet.univ
  | cons i w ih => exact ((g.invariant.measurable.iterate _) (g.sets i)).inter ih

/-- Borel inverse. Each inverse word is a finite
composition of measurable inverse branches. -/
theorem back_measurable (w : List ι) : Measurable (B.back w) := by
  induction w with
  | nil => exact measurable_id
  | cons i w ih => exact ih.comp (g.inverse i)

/-- Right inverse. The full sequence of returns
undoes the inverse word at every future. -/
theorem word_right (w : List ι) (x : X) : F^[w.length] (B.back w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [List.length_cons,iterate_succ_apply']
    exact (congrArg F (ih (B.inverse i x))).trans (g.right i x)

/-- Departure membership. The inverse word lands
in the specified word strip. -/
theorem word_inside (w : List ι) (x : X) : B.back w x ∈ wordStrip F A w := by
  induction w generalizing x with
  | nil => trivial
  | cons i w ih =>
    refine ⟨?_,ih (B.inverse i x)⟩
    change F^[w.length] (B.back w (B.inverse i x)) ∈ A i
    rw [g.word_right]
    exact g.inside i x

/-- Left inverse. On the word strip the inverse
word recovers the original point. -/
theorem word_left (w : List ι) (x : X) (hx : x ∈ wordStrip F A w) :
    B.back w (F^[w.length] x) = x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.length_cons,iterate_succ_apply']
    change B.back w (B.inverse i (F (F^[w.length] x))) = x
    rw [g.left i _ hx.1]
    exact ih hx.2

/-- Strip image. The recursive departure conditions
describe exactly the image of the inverse word. -/
theorem word_range (w : List ι) : wordStrip F A w = range (B.back w) := by
  exact Set.ext fun x => ⟨fun hx => ⟨_,g.word_left w x hx⟩,by
    rintro ⟨y,rfl⟩
    exact g.word_inside w y⟩

end StripLaw
end Flows.Framework

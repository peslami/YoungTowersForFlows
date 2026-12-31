module

public import Flows.Framework.ReturnMaps.RoofSeries
public import ErgodicTheory.NaturalExtension.Return

/-! # A section with symbolic pasts

The future coordinate belongs to the domain of all forward returns.
The map from the symbolic rectangle to the original section need
not be injective. A prior departure is obtained by reading the
most recent past symbol.
-/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
open Tower Past
variable {S X ι M : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S}

/-- Symbolic section data. The inverse branch
has the specified label at every future. The branch formula records
the section hit before changing the origins. -/
structure MapSection (P : SectionMap ψ S) (X ι : Type*) [MeasurableSpace X]
    [MeasurableSpace ι] where
  F : X → X
  label : X → ι
  pre : ι → X → X
  length : ι → ℕ
  point : X × (ℕ → ι) → S
  prev : S → S
  inverse : LeftInverse prev P.f
  past : Measurable prev
  future : Measurable F
  symbol : Measurable label
  chart : Measurable point
  positive : ∀ i, 0 < length i
  inside : ∀ i x, label (pre i x) = i
  right : ∀ i x, F (pre i x) = x
  hit : ∀ x y, P.f^[length (label x)] (point (x,y)) = point (F x,prepend (label x) y)

namespace MapSection
variable (D : MapSection P X ι)

/-- Common future cylinder. The next `N`
departures have identical strip labels. -/
def common (x z : X) (N : ℕ) : Prop :=
  ∀ j < N, D.label (D.F^[j] x) = D.label (D.F^[j] z)

/-- Cylinder length in section steps. Sum the
original section lengths of the successive returns. -/
def steps (D : MapSection P X ι) : ℕ → X → ℕ
  | 0, _ => 0
  | n+1, x => D.length (D.label x) + D.steps n (D.F x)

/-- Length lower bound. Every return requires at
least one step of the section map. -/
theorem steps_lower (n : ℕ) (x : X) : n ≤ D.steps n x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [steps,add_comm (D.length _)]
    exact Nat.add_le_add (ih _) (D.positive _)

/-- Equal total lengths. The number of section steps
is constant on a common cylinder. -/
theorem steps_eq {x z : X} {n : ℕ} (h : D.common x z n) : D.steps n x = D.steps n z := by
  induction n generalizing x z with
  | zero => rfl
  | succ n ih =>
    have he : D.label x = D.label z := h 0 (Nat.succ_pos n)
    rw [steps,steps,he,ih (x := D.F x) (z := D.F z)
      (fun j hj => h (j+1) (Nat.succ_lt_succ hj))]

/-- Preceding cylinder. Prepending a common
departure increases the common length by one return. -/
theorem common_pre {x z : X} {n : ℕ} (h : D.common x z n) (i : ι) :
    D.common (D.pre i x) (D.pre i z) (n+1) := by
  rintro (_ | j) hj
  · exact (D.inside i x).trans (D.inside i z).symm
  · rw [iterate_succ_apply,iterate_succ_apply,D.right,D.right]
    exact h j (Nat.lt_of_succ_lt_succ hj)

/-- Earlier section point. Advancing from the
previous strip restores the original symbolic past. -/
theorem earlier (x : X) (y : ℕ → ι) :
    P.f^[D.length (y 0)] (D.point (D.pre (y 0) x,tail y)) = D.point (x,y) := by
  have he : prepend (y 0) (tail y) = y := by funext n; cases n <;> rfl
  simpa only [D.inside,D.right,he] using D.hit (D.pre (y 0) x) (tail y)

end MapSection
end Flows.Framework

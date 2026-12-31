module

public import Flows.Framework.ReturnMaps.ItineraryBorel
public import Flows.Framework.Suspension.StandardCoordinate
public import Flows.Framework.Sections.SectionReturn

/-! # Finite agreement classes on a general section -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical
noncomputable section
namespace Flows.Framework
variable {S X Y : Type*} [MeasurableSpace S]

/-- Finite agreement on regular states. The space S
consists of the regular states. Only nonempty finite index intervals are
needed. The last clause is the separating consequence of (Q5). -/
structure SectionAgreement (S : Type*) [MeasurableSpace S] where
  agree : ℤ → ℤ → S → S → Prop
  equiv : ∀ i j, i ≤ j → Equivalence (agree i j)
  classes : ∀ i j, i ≤ j → (range (fun p => {q | agree i j p q})).Countable
  borel : ∀ i j, i ≤ j → ∀ p, MeasurableSet {q | agree i j p q}
  mono : ∀ {i j k l p q}, agree i j p q → i ≤ k → k ≤ l → l ≤ j → agree k l p q
  glue : ∀ {i j k p q}, i ≤ j → j ≤ k → agree i j p q → agree j k p q → agree i k p q
  separates : ∀ p q, (∀ n : ℕ, agree (-n) n p q) → p = q

namespace SectionAgreement
variable (A : SectionAgreement S)

/-- Class labels. Enumerate the distinct Borel classes
of one interval. Only equality of labels at the same depth is used. -/
theorem class_labels (i j : ℤ) (h : i ≤ j) :
    ∃ a : S → ℕ, Measurable a ∧ ∀ p q, a p = a q ↔ A.agree i j p q := by
  let b : S → Set S := fun p => {q | A.agree i j p q}
  obtain ⟨u,hu⟩ := (A.classes i j h).exists_injective_nat
  let a := fun p => u (rangeFactorization b p)
  have he (p q : S) : a p = a q ↔ A.agree i j p q := by
    change u (rangeFactorization b p) = u (rangeFactorization b q) ↔ _
    rw [hu.eq_iff,Subtype.ext_iff]
    change b p = b q ↔ _
    have H := A.equiv i j h
    constructor
    · intro e
      exact (show q ∈ b p from e.symm ▸ (show q ∈ b q from H.refl q))
    · intro e
      ext z
      exact ⟨fun h => H.trans (H.symm e) h,fun h => H.trans e h⟩
  refine ⟨a,measurable_to_countable fun p => ?_,he⟩
  have hb : a ⁻¹' {a p} = {q | A.agree i j p q} := by
    ext q
    rw [mem_preimage,mem_singleton_iff,eq_comm,he]
    rfl
  rw [hb]
  exact A.borel i j h p

/-- Future itinerary. Index n records agreement from
zero through n+1, so the first differing index equals the last common
time when the states agree at zero. -/
def future (p : S) (n : ℕ) := (A.class_labels 0 (n+1) (by omega)).choose p

/-- Past itinerary. The corresponding interval runs
from −(n+1) through zero. -/
def past (p : S) (n : ℕ) := (A.class_labels (-(n+1:ℤ)) 0 (by omega)).choose p

/-- Measurable itineraries. Check every finite class. -/
theorem measurable : Measurable A.future ∧ Measurable A.past :=
  ⟨Measurable.of_eval (fun n : ℕ => (A.class_labels 0 (n+1) (by omega)).choose_spec.1),
    Measurable.of_eval (fun n : ℕ => (A.class_labels (-(n+1:ℤ)) 0 (by omega)).choose_spec.1)⟩

/-- Future test. Equality of the nth coordinate tests
the entire initial interval. -/
theorem future_eq (p q : S) (n : ℕ) :
    A.future p n = A.future q n ↔ A.agree 0 (n+1) p q :=
  (A.class_labels 0 (n+1) (by omega)).choose_spec.2 p q

/-- Past test. Equality at depth n tests the entire
backward interval. -/
theorem past_eq (p q : S) (n : ℕ) :
    A.past p n = A.past q n ↔ A.agree (-(n+1:ℤ)) 0 p q :=
  (A.class_labels (-(n+1:ℤ)) 0 (by omega)).choose_spec.2 p q

/-- Joint separation. Glue the two finite intervals at
the common index zero and then use separation. -/
theorem injective : Injective (fun p => (A.future p,A.past p)) := by
  intro p q he
  obtain ⟨hf,hp⟩ := Prod.mk.inj he
  apply A.separates
  intro n
  have h := A.glue (by omega) (by omega) ((A.past_eq p q n).mp (congrFun hp n))
    ((A.future_eq p q n).mp (congrFun hf n))
  exact A.mono h (by omega) (by omega) (by omega)

end SectionAgreement
end Flows.Framework

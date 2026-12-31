module

public import Flows.Framework.Towers.WordStrips

/-! # Coverage by word strips

For a fixed block length the departure domain is exactly the set
where all required one-step departures are defined. Uniqueness of
the strip labels is needed only almost everywhere.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}

/-- Word domain. This pointwise equivalence keeps
the original domain of the partial return at every step. -/
theorem word_domain (F : X → X) (A : ι → Set X) (k : ℕ) (x : X) :
    (∃ w : List ι, w.length = k ∧ x ∈ wordStrip F A w) ↔
      ∀ j < k, F^[j] x ∈ ⋃ i, A i := by
  induction k with
  | zero => exact ⟨fun _ j hj => (Nat.not_lt_zero _ hj).elim,fun _ => ⟨[],rfl,trivial⟩⟩
  | succ k ih =>
    constructor
    · rintro ⟨_ | ⟨i,w⟩,hw,h⟩
      · simp at hw
      have he := Nat.succ.inj hw
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact ih.mp ⟨w,he,h.2⟩ j hj
      · rw [← he]
        exact mem_iUnion.mpr ⟨i,h.1⟩
    · intro h
      obtain ⟨w,hw,hx⟩ := ih.mpr fun j hj => h j (Nat.lt_succ_of_lt hj)
      obtain ⟨i,hi⟩ := mem_iUnion.mp (h k (Nat.lt_succ_self k))
      exact ⟨i :: w,congrArg Nat.succ hw,by
        rw [wordStrip,hw]
        exact ⟨hi,hx⟩⟩

/-- Block strips. Index the words of a fixed
length by tuples with that many entries. -/
def blockStrip (F : X → X) (A : ι → Set X) (k : ℕ) (w : Fin k → ι) : Set X :=
  wordStrip F A (List.ofFn w)

/-- Block domain. Every list of the required
length occurs among the tuples. -/
theorem block_domain (F : X → X) (A : ι → Set X) (k : ℕ) (x : X) :
    x ∈ ⋃ w, blockStrip F A k w ↔ ∀ j < k, F^[j] x ∈ ⋃ i, A i := by
  rw [← word_domain,mem_iUnion]
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_,List.length_ofFn,h⟩
  · rintro ⟨w,rfl,h⟩
    exact ⟨w.get,by simpa [blockStrip] using h⟩

namespace StripLaw
variable [MeasurableSpace X] {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}
    {q : ι → X → ℝ} {μ : Measure X} (g : StripLaw B q F A μ)
include g

/-- Coverage. The finitely many required
departures are defined almost everywhere by invariance. -/
theorem block_cover (k : ℕ) : ∀ᵐ x ∂μ, x ∈ ⋃ w, blockStrip F A k w := by
  filter_upwards [ae_all_iff.mpr fun j => (g.invariant.iterate j).quasiMeasurePreserving.ae
    g.cover] with x hx
  exact (block_domain F A k x).mpr fun j _ => hx j

/-- Unique word. Match the final departures and
then remove them from both words. -/
theorem word_unique [Countable ι] : ∀ᵐ x ∂μ, ∀ w v : List ι, w.length = v.length →
    x ∈ wordStrip F A w → x ∈ wordStrip F A v → w = v := by
  filter_upwards [ae_all_iff.mpr fun j => (g.invariant.iterate j).quasiMeasurePreserving.ae
    g.unique] with x hx
  intro w
  induction w with
  | nil => intro v h _ _; simpa using h.symm
  | cons i w ih =>
    rintro (_ | ⟨j,v⟩) he hw hv
    · simp at he
    have h := Nat.succ.inj he
    obtain rfl := ih v h hw.2 hv.2
    exact congrArg (fun a => a :: w) ((hx w.length).unique hw.1 hv.1)

/-- Null overlaps. Distinct tuples of the same
length have almost disjoint strips. -/
theorem block_disjoint [Countable ι] (k : ℕ) :
    Pairwise (onFun (AEDisjoint μ) (blockStrip F A k)) := by
  intro u v h
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [g.word_unique] with x hx
  exact fun hp => h (List.ofFn_injective (hx _ _ (by simp) hp.1 hp.2))

end StripLaw
end Flows.Framework

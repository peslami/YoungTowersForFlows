import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union

/-! # Packing of exceptional collision intervals in Lemma 20.6(i) -/

open Finset
namespace Flows.Billiards3D.Visits

/-- Mark. -/
abbrev Mark := ℤ × ℕ

/-- A mark consists of a center and a positive scale.
Each of two separated centers has room for its own recovery time. -/
def Apart (A : ℕ) (p q : Mark) : Prop :=
  p.1 + (A*p.2 : ℕ) < q.1 ∨ q.1 + (A*q.2 : ℕ) < p.1

/-- The closed interval with the prescribed integer radius. -/
def window (D : ℕ) (p : Mark) :=
  Finset.Icc (p.1 - (D*p.2 : ℕ)) (p.1 + (D*p.2 : ℕ))

variable {A : ℕ} {p q : Mark}

/-- A discarded interval lies in the enlarged window
of the first longer interval that excludes it. -/
theorem absorb (h : ¬ Apart A p q) (hl : q.2 ≤ p.2) :
    window 5 q ⊆ window (A+5) p := by
  have hh := Nat.mul_le_mul_left A hl
  have ht := Nat.mul_le_mul_left 5 hl
  unfold Apart at h
  intro j hj
  simp only [window,mem_Icc,Nat.add_mul] at hj ⊢
  omega

/-- Greedy selection in nonincreasing order of scale. -/
theorem pack (A : ℕ) (s : Finset Mark) :
    ∃ t ⊆ s, (t : Set Mark).Pairwise (Apart A) ∧
      s.biUnion (window 5) ⊆ t.biUnion (window (A+5)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.Nonempty
    · obtain ⟨p,hp,hmax⟩ := s.exists_max_image Prod.snd he
      let r := s.filter (Apart A p)
      have hr : r ⊆ s := filter_subset _ _
      have ho : p ∉ r := by simp [r,Apart]; intro; rw [← Nat.cast_mul]; exact Int.natCast_nonneg _
      obtain ⟨t,ht,hpair,hcov⟩ := ih r ⟨hr,fun h => ho (h hp)⟩
      refine ⟨insert p t,insert_subset hp (ht.trans hr),?_,?_⟩
      · intro i hi j hj hij
        rcases mem_insert.mp hi with rfl|his <;> rcases mem_insert.mp hj with rfl|hjs
        · exact False.elim (hij rfl)
        · exact (mem_filter.mp (ht hjs)).2
        · exact Or.symm (mem_filter.mp (ht his)).2
        · exact hpair his hjs hij
      intro j hj
      obtain ⟨q,hq,hj⟩ := mem_biUnion.mp hj
      by_cases h : Apart A p q
      · have hn := hcov (mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,h⟩,hj⟩)
        exact biUnion_subset_biUnion_of_subset_left _ (subset_insert _ _) hn
      exact mem_biUnion.mpr ⟨p,mem_insert_self _ _,absorb h (hmax _ hq) hj⟩
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact ⟨∅,by simp⟩

/-- Count integer indices in the enlarged intervals. -/
theorem length_charge (D : ℕ) (s : Finset Mark) (hs : ∀ p ∈ s, 0 < p.2) :
    (s.biUnion (window D)).card ≤ (2*D+1) * ∑ p ∈ s, p.2 := by
  refine card_biUnion_le.trans ?_
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  have h := hs p hp
  rw [window,Int.card_Icc,add_mul,one_mul,mul_assoc]
  omega

end Flows.Billiards3D.Visits

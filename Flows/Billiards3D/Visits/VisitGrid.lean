import Flows.Billiards3D.Visits.VisitPacking
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Sum the costs over centers and scales in Lemma 20.6(i) -/

open Finset Real
noncomputable section
namespace Flows.Billiards3D.Visits

/-- Include all centers whose window can meet the
observation interval. The length cutoff will tend to infinity. -/
def centers (n l : ℕ) : Finset Mark :=
  (Finset.Icc (-(5*l : ℕ) : ℤ) ((n:ℤ) + (5*l : ℕ))).image (fun i => (i,l))

/-- Grid. -/
def grid (n k N : ℕ) := (Finset.Ioc k N).biUnion (centers n)

/-- Mem centers. -/
theorem mem_centers {p : Mark} {n l : ℕ} :
    p ∈ centers n l ↔ p.2 = l ∧ -(5*l : ℕ) ≤ (p.1 : ℤ) ∧ p.1 ≤ (n:ℤ) + (5*l : ℕ) := by
  rcases p with ⟨i,j⟩
  simp [centers,and_comm,eq_comm]

/-- Mem grid. -/
theorem mem_grid {p : Mark} {n k N : ℕ} :
    p ∈ grid n k N ↔ (k < p.2 ∧ p.2 ≤ N) ∧
      -(5*p.2 : ℕ) ≤ p.1 ∧ p.1 ≤ (n:ℤ) + (5*p.2 : ℕ) := by
  simp only [grid,mem_biUnion,mem_centers,mem_Ioc]
  constructor
  · rintro ⟨l,hl,rfl,h⟩
    exact ⟨hl,h⟩
  · exact fun h => ⟨_,h.1,rfl,h.2⟩

/-- Bound the number of possible centers at a fixed scale. -/
theorem center_bound (n l : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ l) :
    (centers n l).card ≤ n*(12*l) := by
  refine card_image_le.trans ?_
  rw [Int.card_Icc]
  have h : n + 5*l + 1 + 5*l ≤ n*(12*l) := by nlinarith
  omega

/-- Summability absorbs the centers outside the central
interval, uniformly in the upper cutoff. -/
theorem grid_cost {r K ε : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (he : 0 < ε) (k₀ : ℕ) :
    ∃ k ≥ k₀, ∀ n : ℕ, 1 ≤ n → ∀ N : ℕ,
      (∑ p ∈ grid n k N, K * exp (-r*p.2)) ≤ ε*n := by
  have ht := (summable_pow_mul_exp_neg_nat_mul 1 hr).mul_left (12*K)
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp ht ε he
  let k := max k₀ (s.sup id)
  refine ⟨k,le_max_left _ _,?_⟩
  intro n hn N
  have hd : Disjoint (Ioc k N) s := by
    refine disjoint_left.mpr fun l hl hl' => ?_
    exact (mem_Ioc.mp hl).1.not_ge ((le_sup (f := id) hl').trans (le_max_right _ _))
  have hp : (↑(Ioc k N) : Set ℕ).PairwiseDisjoint (centers n) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun p hi hj =>
      hij ((mem_centers.mp hi).1.symm.trans (mem_centers.mp hj).1)
  unfold grid
  rw [sum_biUnion hp,mul_comm ε]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hs _ hd).le)) (Nat.cast_nonneg n))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro l hl
  calc
    _ = ((centers n l).card : ℝ) * (K * exp (-r*l)) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun p h => by rw [(mem_centers.mp h).1]
    _ ≤ ((n*(12*l) : ℕ) : ℝ) * (K * exp (-r*l)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast center_bound n l hn (Nat.zero_lt_of_lt (mem_Ioc.mp hl).1)) (by positivity)
    _ = _ := by push_cast; ring

end Flows.Billiards3D.Visits

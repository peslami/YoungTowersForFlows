import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The distance given by the last index of agreement.
The construction follows the cylinder basis argument of Mathlib's PiNat.metricSpace.
The value at words with different initial letters extends the distance by one -/

open Real Set PiNat
open scoped Classical
noncomputable section
namespace Flows.Billiards3D.Section.Word

variable {X : Type} {γ : ℝ} {x y : ℕ → X}

/-- Distance of words. -/
def gap (γ : ℝ) (x y : ℕ → X) : ℝ :=
  if x = y then 0 else exp (-γ*((firstDiff x y - 1 : ℕ) : ℝ))

/-- Gap self. -/
theorem gap_self (γ : ℝ) (x : ℕ → X) : gap γ x x = 0 := ite_eq_left rfl

/-- Gap comm. -/
theorem gap_comm (γ : ℝ) (x y : ℕ → X) : gap γ x y = gap γ y x := by
  unfold gap
  rw [firstDiff_comm,@eq_comm _ x y]

/-- Gap nonneg. -/
theorem gap_nonneg (γ : ℝ) (x y : ℕ → X) : 0 ≤ gap γ x y := by
  unfold gap
  split <;> positivity

/-- Exp mono. -/
theorem exp_mono (hγ : 0 < γ) {n m : ℕ} (h : n ≤ m) :
    exp (-γ*m) ≤ exp (-γ*n) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr h) (neg_nonpos.mpr hγ.le))

/-- The strong triangle inequality. -/
theorem gap_max (hγ : 0 < γ) (x y z : ℕ → X) :
    gap γ x z ≤ max (gap γ x y) (gap γ y z) := by
  by_cases hx : x = y
  · subst y; exact le_max_right _ _
  by_cases hy : y = z
  · subst y; exact le_max_left _ _
  by_cases hz : x = z
  · subst z; rw [gap_self]; exact (gap_nonneg _ _ _).trans (le_max_left _ _)
  simp only [gap,ite_eq_right hx,ite_eq_right hy,ite_eq_right hz]
  rcases min_le_iff.mp (min_firstDiff_le x y z hz) with h | h
  · exact (exp_mono hγ (Nat.sub_le_sub_right h 1)).trans (le_max_left _ _)
  · exact (exp_mono hγ (Nat.sub_le_sub_right h 1)).trans (le_max_right _ _)

variable [TopologicalSpace X] [DiscreteTopology X]

/-- The cylinder topology. -/
theorem open_iff_gap (hγ : 0 < γ) (s : Set (ℕ → X)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, gap γ x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨v, ⟨y,n,rfl⟩,h,hv⟩ :
        ∃ v ∈ {u | ∃ (y : ℕ → X) (n : ℕ), u = cylinder y n}, x ∈ v ∧ v ⊆ s :=
      (isTopologicalBasis_cylinders (fun _ => X)).exists_subset_of_mem_open hx hs
    rw [← mem_cylinder_iff_eq.mp h] at hv
    refine ⟨exp (-γ*n),exp_pos _,?_⟩
    intro z hz
    by_cases he : x = z
    · exact he ▸ hx
    rw [gap,ite_eq_right he] at hz
    refine hv ((mem_cylinder_comm x z n).mpr ((mem_cylinder_iff_le_firstDiff he n).mpr ?_))
    by_contra! hh
    exact (exp_mono hγ (show firstDiff x z - 1 ≤ n by omega)).not_gt hz
  intro h
  refine (isTopologicalBasis_cylinders (fun _ => X)).isOpen_iff.mpr fun x hx => ?_
  obtain ⟨ε,hε,he⟩ := h x hx
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (exp_lt_one_iff.mpr (neg_neg_of_pos hγ))
  rw [← exp_nat_mul,mul_comm] at hn
  refine ⟨cylinder x (n+1),⟨x,n+1,rfl⟩,self_mem_cylinder x _,?_⟩
  intro y hy
  by_cases he' : y = x
  · exact he'.symm ▸ hx
  apply he
  rw [gap_comm,gap,ite_eq_right he']
  have h' := (mem_cylinder_iff_le_firstDiff he' _).mp hy
  exact (exp_mono hγ (show n ≤ firstDiff y x - 1 by omega)).trans_lt hn

/-- Metric on the space of words. -/
@[instance_reducible]
def metric (X : Type) [TopologicalSpace X] [DiscreteTopology X] (hγ : 0 < γ) :
    MetricSpace (ℕ → X) :=
  MetricSpace.ofDistTopology (gap γ) (gap_self γ) (gap_comm γ)
    (fun x y z => (gap_max hγ x y z).trans (max_le
      (le_add_of_nonneg_right (gap_nonneg _ _ _)) (le_add_of_nonneg_left (gap_nonneg _ _ _))))
    (open_iff_gap hγ) (by
      intro x y h
      by_contra he
      rw [gap,ite_eq_right he] at h
      exact (exp_pos _).ne' h)

end Flows.Billiards3D.Section.Word

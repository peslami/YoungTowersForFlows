module

public import Flows.Framework.Towers.BlockEstimates

/-! # Regrouping a symbolic past

Each successive block begins where the previous block ends.
Within a block the most recent label still comes first.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
namespace Past
open PiNat

/-- Past in blocks. Consecutive blocks have
equal length and start at multiples of that length. -/
def blocks (k : ℕ) (u : ℕ → ι) (n : ℕ) (j : Fin k) : ι := u (n*k+j.val)

/-- Regrouping equivalence. Quotient and
remainder recover the block and the position within it. -/
def regroup [MeasurableSpace ι] {k : ℕ} (hk : 0 < k) :
    (ℕ → ι) ≃ᵐ (ℕ → Fin k → ι) where
  toFun := blocks k
  invFun v n := v (n/k) ⟨n%k,Nat.mod_lt _ hk⟩
  left_inv u := by
    funext n
    simp only [blocks,Nat.mul_comm (n/k),Nat.div_add_mod]
  right_inv v := by
    funext n j
    simp only [blocks,Nat.mul_comm n k,Nat.mul_add_div hk,Nat.div_eq_of_lt j.isLt,
      Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  measurable_toFun := Measurable.of_eval fun n => Measurable.of_eval fun j =>
    measurable_pi_apply (n*k+j.val)
  measurable_invFun := Measurable.of_eval fun n =>
    (measurable_pi_apply (⟨n%k,Nat.mod_lt _ hk⟩ : Fin k)).comp (measurable_pi_apply (n/k))

/-- Cylinder preimage. Specifying the first
`n` blocks specifies the first `n*k` original labels. -/
theorem blocks_cylinder {k : ℕ} (hk : 0 < k) (u : ℕ → ι) (n : ℕ) :
    blocks k ⁻¹' cylinder (blocks k u) n = cylinder u (n*k) := by
  ext v
  constructor
  · intro h j hj
    have he := congrFun (h (j/k) ((Nat.div_lt_iff_lt_mul hk).mpr hj))
      (⟨j%k,Nat.mod_lt j hk⟩ : Fin k)
    simpa only [blocks,Nat.mul_comm (j/k),Nat.div_add_mod] using he
  · intro h j hj
    funext a
    exact h (j*k+a.val) (lt_of_lt_of_le
      (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left a.isLt _)
      (Nat.mul_le_mul_right k (Nat.succ_le_of_lt hj)))

/-- Expansion of a block prefix. Read the labels
of the successive tuples in order. -/
theorem expand_blocks (k : ℕ) (u : ℕ → ι) (n : ℕ) :
    (pastWord (blocks k u) n |>.map List.ofFn).flatten = pastWord u (n*k) := by
  unfold pastWord
  rw [List.map_ofFn,List.ofFn_mul]
  rfl

end Past
end Flows.Framework

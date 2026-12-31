module

public import Flows.Framework.ReturnMaps.HolonomySeries

/-! # Section steps and the return Jacobian -/

@[expose] public section
open MeasureTheory Set Function Filter Topology
namespace Flows.Framework.PlaqueJacobian
open Tower
variable {S X Y ι : Type*} {F : X → X} {A : ι → Set X} {e : ι → Y → Y}
    {f : S → S} {p : X × Y → S} {l : ι → ℕ} {φ : S → ℝ}
    {H : Y → Y → X → ℝ} {K β : ℝ}

/-- Logarithmic return Jacobian. Sum the
one-step logarithmic Jacobian along the given section orbit. -/
def returnLog (f : S → S) (p : X × Y → S) (φ : S → ℝ) (l : ι → ℕ)
    (i : ι) (x : X) (y : Y) := elapsed f φ (l i) (p (x,y))

/-- Steps to the j-th return. The next
strip is read at the future reached after the preceding returns. -/
noncomputable def countSteps (l : ι → ℕ) (x : futures F A) : ℕ → ℕ
  | 0 => 0
  | j+1 => countSteps l x j + l (futures.label (futures.shift^[j] x))

/-- Time left after the first return. Each
additional return contributes at least one section step. -/
theorem steps_after (hl : ∀ i, 0 < l i) (x : futures F A) (j : ℕ) :
    l (futures.label x) + j ≤ countSteps l x (j+1) := by
  induction j with
  | zero => simp [countSteps]
  | succ j ih =>
    rw [countSteps,← Nat.add_assoc]
    exact Nat.add_le_add ih (hl _)

/-- Geometric endpoints. Both points on a stable
plaque experience exactly the same sequence of return lengths. -/
theorem endpoints
    (hit : ∀ i x, x ∈ A i → ∀ y, f^[l i] (p (x,y)) = p (F x,e i y))
    (x : futures F A) (y : Y) (j : ℕ) :
    f^[countSteps l x j] (p (x.val,y)) =
      p ((futures.shift^[j] x).val,along e x y j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [countSteps,add_comm,iterate_add_apply,ih,hit _ _ (futures.inside _),
      iterate_succ_apply',along]
    rfl

/-- Unstable distortion of one return. Reverse
the finite sum. Its last step still has at least n steps to the
end of the common cylinder, counting that step itself. -/
theorem return_bound {a b : S} {m n N : ℕ} (hK : 0 ≤ K) (hb : 0 < β) (hs : β < 1)
    (hm : m + n ≤ N + 1)
    (h : ∀ j < m, |φ (f^[j] a) - φ (f^[j] b)| ≤ K * β ^ (N-j)) :
    |elapsed f φ m a - elapsed f φ m b| ≤ K * (1-β)⁻¹ * β ^ n := by
  rw [elapsed_eq,elapsed_eq,← Finset.sum_sub_distrib,mul_right_comm,
    ← tsum_geometric_of_lt_one hb.le hs,← tsum_mul_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum := (summable_geometric_of_lt_one hb.le hs).mul_left (K * β ^ n)
  refine le_trans ?_ (hsum.sum_le_tsum (Finset.range m) (fun j _ => by positivity))
  rw [← Finset.sum_range_reflect (fun j => K * β ^ n * β ^ j) m]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  refine (h j hj').trans ?_
  rw [mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le hs.le (by omega)) hK

end Flows.Framework.PlaqueJacobian

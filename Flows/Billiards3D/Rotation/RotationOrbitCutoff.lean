import Flows.Billiards3D.Rotation.RotationOrbitFlow
import Flows.Billiards3D.Transport.EndLocalTime

/-! # A common terminal index for the moving section clocks -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a u : E2} {r d L h : ℝ}
open EndLocal
variable {n : ℕ} {t s D : ℝ}

/-- Remaining time cutoff.
Use the full observation at the plane, then the cutoff measured from
the immediately preceding collision. -/
def arrivalGate (P : Params) (n : ℕ) (t t' : ℝ) :=
  if n = 0 then 1 else ramp ((t-t'+P.sf)/P.sf)

/-- Difference of consecutive time cutoffs. -/
theorem delta_gate (n : ℕ) :
    delta T P (decide (n = 0)) t (arrivalAt T P F τ g z a u n+s)
      (state T P F τ g z a u n) =
    arrivalGate P n t (arrivalAt T P F τ g z a u n+s) -
      arrivalGate P (n+1) t (arrivalAt T P F τ g z a u (n+1)+s) := by
  simp only [delta,arrivalGate,decide_eq_true_eq,Nat.add_one_ne_zero,↓reduceIte,arrivalAt_succ]
  rw [show t-(arrivalAt T P F τ g z a u n + T.tau1 (state T P F τ g z a u n) + P.sf+s)+P.sf =
    t-(arrivalAt T P F τ g z a u n+s)-T.tau1 (state T P F τ g z a u n) by ring]

/-- Sum through a fixed section. -/
theorem delta_sum (N : ℕ) :
    (∑ n ∈ Finset.range N, delta T P (decide (n = 0)) t
      (arrivalAt T P F τ g z a u n+s) (state T P F τ g z a u n)) =
    1 - arrivalGate P N t (arrivalAt T P F τ g z a u N+s) := by
  induction N with
  | zero => simp [arrivalGate]
  | succ n ih => rw [Finset.sum_range_succ,ih,delta_gate]; ring

/-- Terminal section.
The index is uniform in the disk, plane, tilt and all time shifts of
absolute value at most D. Both the cutoff and its difference vanish. -/
theorem terminal_index (T : Table) (P : Params) (t D : ℝ) :
    ∃ N : ℕ, 0 < N ∧
    ∀ {F : Plane} {τ : E2 → ℝ} {g : E2 → E2} {z a u : E2} {s : ℝ},
      |time τ z a u| ≤ P.sf → |s| ≤ D →
      ∀ n : ℕ, N ≤ n →
        arrivalGate P n t (arrivalAt T P F τ g z a u n+s) = 0 ∧
        delta T P (decide (n = 0)) t (arrivalAt T P F τ g z a u n+s)
          (state T P F τ g z a u n) = 0 ∧
        (∑ k ∈ Finset.range n, delta T P (decide (k = 0)) t
          (arrivalAt T P F τ g z a u k+s) (state T P F τ g z a u k)) = 1 := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((t+2*P.sf+D)/P.sf)
  refine ⟨m+1,by omega,?_⟩
  intro F τ g z a u s ht hs n hn
  have he (k : ℕ) (hk : m+1 ≤ k) :
      arrivalGate P k t (arrivalAt T P F τ g z a u k+s) = 0 := by
    have htk := (div_lt_iff₀ P.sf_pos).mp hm
    have hb := mul_le_mul_of_nonneg_right
      (show (m:ℝ) ≤ k by exact_mod_cast (show m ≤ k by omega)) P.sf_pos.le
    have hneg : t - (arrivalAt T P F τ g z a u k + s) + P.sf ≤ 0 := by
      linarith only [htk,hb,(abs_le.mp ht).1,(abs_le.mp hs).1,
        arrivalAt_lower (T:=T) (P:=P) (F:=F) (τ:=τ) (g:=g) (z:=z) (a:=a) (u:=u) k]
    rw [arrivalGate,ite_eq_right (by omega : k ≠ 0),ramp,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg hneg P.sf_pos.le),min_eq_right zero_le_one]
  rw [delta_gate,delta_sum,he n hn,he (n+1) (by omega),sub_zero,sub_zero]
  exact ⟨rfl,rfl,rfl⟩

end Flows.Billiards3D.Front.Rotation

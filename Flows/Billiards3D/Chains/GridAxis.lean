import Flows.Billiards3D.Chains.GridRoute
/-! # Midpoint coordinates for overlapping intervals -/
open Finset Set
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Grid
open Pencil
local notation "Z" => Plane × Plane
variable {k : ℕ} {d : ℝ}

def axisCenter (z d : ℝ) (n : Fin k) : ℝ :=
  z - d/2 + ((n.val : ℝ) + 1/2) * (d/k)

theorem axis_cover {x z : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hx : |x-z| < d/2) :
    ∃ n : Fin k, |x-axisCenter z d n| < (2*d/k)/2 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hp := div_pos hd hk'
  have hm : (k:ℝ)*(d/k) = d := mul_div_cancel₀ _ hk'.ne'
  let t := (x-z+d/2)/(d/k)
  obtain ⟨l,h⟩ := abs_lt.mp hx
  have hn : 0 ≤ t := div_nonneg (by linarith) hp.le
  have hu : t < k := (div_lt_iff₀ hp).mpr (by linarith)
  refine ⟨⟨⌊t⌋₊,(Nat.floor_lt hn).mpr hu⟩,?_⟩
  have e := (le_div_iff₀ hp).mp (Nat.floor_le hn)
  change (⌊t⌋₊:ℝ) * (d/k) ≤ _ at e
  have f := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one t)
  rw [axisCenter,mul_div_assoc]
  change |x - (z-d/2+((⌊t⌋₊:ℝ)+1/2)*(d/k))| < _
  rw [abs_lt]
  constructor <;> linarith

theorem axis_inside {x z : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (n : Fin k)
    (hx : |x-axisCenter z d n| < (2*d/k)/2) : |x-z| < 2*d/2 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp := div_pos hd (show (0:ℝ) < k by linarith)
  have hm : (k:ℝ)*(d/k) = d := mul_div_cancel₀ _ (by linarith)
  have h₀ := mul_le_mul_of_nonneg_right hk' hp.le
  have h₁ := mul_le_mul_of_nonneg_right (show (n.val:ℝ)+1 ≤ k by exact_mod_cast n.isLt) hp.le
  have h₂ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n.val) hp.le
  rw [axisCenter,mul_div_assoc,abs_lt] at hx
  rw [abs_lt]
  constructor <;> linarith

theorem axis_common (z : ℝ) (hd : 0 < d) (hk : 0 < k) {n m : Fin k}
    (hn : n.val ≤ m.val+1 ∧ m.val ≤ n.val+1) :
    |axisCenter z d n-axisCenter z d m| ≤ (2*d/k)/2 := by
  have hp := div_pos hd (show (0:ℝ) < k by exact_mod_cast hk)
  have h₁ := mul_le_mul_of_nonneg_right (show (n.val:ℝ) ≤ m.val+1 by exact_mod_cast hn.1) hp.le
  have h₂ := mul_le_mul_of_nonneg_right (show (m.val:ℝ) ≤ n.val+1 by exact_mod_cast hn.2) hp.le
  rw [axisCenter,axisCenter,mul_div_assoc,abs_le]
  constructor <;> linarith

theorem axis_overlap {x z : ℝ} (hd : 0 < d) (hk : 0 < k) {n m : Fin k}
    (hx : |x-axisCenter z d n| < (2*d/k)/2)
    (hy : |x-axisCenter z d m| < (2*d/k)/2) :
    n.val ≤ m.val+1 := by
  by_contra! h
  have hp := div_pos hd (show (0:ℝ) < k by exact_mod_cast hk)
  have h₁ := mul_le_mul_of_nonneg_right (show (m.val:ℝ)+2 ≤ n.val by
    exact_mod_cast (show m.val+2 ≤ n.val by omega)) hp.le
  rw [axisCenter,mul_div_assoc,abs_lt] at hx hy
  linarith
end Flows.Billiards3D.Section.Polygon.Grid

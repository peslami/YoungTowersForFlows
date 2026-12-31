import Flows.Billiards3D.Visits.VisitFour
import Flows.Billiards3D.Exchange.Coded

/-! # VisitModulus -/

open Billiard3D Real Set
noncomputable section
namespace Flows.Billiards3D.Section.Block
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} (A : Block S)

/-- Q6. Test initial agreement at one past
and estimate at any two prescribed pasts. -/
def Q6 (H : A.I × A.J → ℝ) (lam C : ℝ) : Prop :=
  ∀ x x' (n : ℕ), (∃ y, Agree (A.orbitAt (x,y)) (A.orbitAt (x',y)) (Icc 0 n)) →
    ∀ y v, dist (A.point (x,y)) (A.point (x',y)) ≤ C * exp (-lam*n) ∧
      |A.a x y v - A.a x' y v| ≤ C * exp (-lam*n) ∧
      |H (x,y) * H (x',v) / (H (x,v) * H (x',y)) - 1| ≤ C * exp (-lam*n)

end Flows.Billiards3D.Section.Block

namespace Flows.Billiards3D.Section
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {S : Projection T M} {z : Orbit T} {β C lam : ℝ} {n₀ N n : ℕ}
  (d : Coded S z β n₀ N C lam)

/-- Agreement at a single past through collision n implies
agreement on the whole interval ending at n at every fixed past. -/
theorem Coded.until {x x' : d.block.I}
    (h : ∃ y, Agree (d.block.orbitAt (x,y)) (d.block.orbitAt (x',y)) (Icc 0 n))
    (v : d.block.J) : Agree (d.block.orbitAt (x,v)) (d.block.orbitAt (x',v)) (Iic n) := by
  obtain ⟨y,hy⟩ := h
  have hp := (d.same_second (x,v) (x',v)).mp rfl
  have h₁ := (d.same_first (x,v) (x,y)).mp rfl
  have h₂ := (d.same_first (x',y) (x',v)).mp rfl
  have h₃ := ((h₁.mono Icc_subset_Ici_self).trans hy).trans (h₂.mono Icc_subset_Ici_self)
  refine (hp.union h₃ ⟨0,by simp⟩).mono ?_
  intro i hi
  exact (le_total i 0).imp id (fun h => ⟨h,hi⟩)

/-- The first two Q6 bounds hold with a common rate
and constants independent of the cutoff and of the density. -/
theorem Coded.future_bounds {x x' : d.block.I}
    (h : ∃ y, Agree (d.block.orbitAt (x,y)) (d.block.orbitAt (x',y)) (Icc 0 n))
    (y v : d.block.J) :
    dist (d.block.point (x,y)) (d.block.point (x',y)) ≤
      (1+offset T)*C*exp (-lam*n) ∧
    |d.block.a x y v - d.block.a x' y v| ≤
      4*C*exp lam*(1-exp (-(lam/3)))⁻¹*exp (-(lam/3)*n) := by
  have hx := d.until h y
  have hv := d.until h v
  have hz : (0:ℤ) ≤ n := by simp
  have hp := hx.projected hz d.horizon S
  rw [Block.orbit_point,Block.orbit_point] at hp
  have ha := d.rates.past _ _ 0 n hz hx
  rw [Int.cast_natCast,Int.cast_zero,sub_zero] at ha
  refine ⟨?_,d.rates.four_sum ((d.same_first (x,y) (x,v)).mp rfl)
    ((d.same_first (x',y) (x',v)).mp rfl) hx hv⟩
  rw [mul_assoc (1+offset T)]
  exact hp.trans (mul_le_mul_of_nonneg_left ha
    (add_nonneg zero_le_one (offset_pos d.horizon).le))

end Flows.Billiards3D.Section

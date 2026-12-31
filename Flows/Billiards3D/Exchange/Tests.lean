import Flows.Billiards3D.Geometry.Agreement

/-! # Tests on a central itinerary and on all the adjacent flights -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Orbit

variable {T : Table} {w u v : Orbit T} {β : ℝ} {n₀ n m N : ℕ}

/-- A lower bound for the flight clearance.
Each closed flight is tested against every lifted ball except its two ends. -/
def Far (w : Orbit T) (i : ℤ) (r : ℝ) : Prop :=
  ∀ b : Fin T.k × (Fin 3 → ℤ), b ≠ w.ball i → b ≠ w.ball (i+1) →
    ∀ t ∈ Icc 0 (w.length i),
      T.radius b.1 + r ≤ ‖(flow0 t (w.col i)).1 - T.ctr b.1 b.2‖

/-- Lower bound for the minimum at collision zero.
The inner product divided by the radius is the outgoing cosine. -/
def Clearance (w : Orbit T) (r : ℝ) : Prop :=
  r ≤ 1 ∧
  r ≤ ⟪(w.col 0).2, (w.col 0).1 - T.ctr (w.ball 0).1 (w.ball 0).2⟫ / T.radius (w.ball 0).1 ∧
  w.Far (-1) r ∧ w.Far 0 r

/-- Mono. -/
theorem Far.mono {i : ℤ} {s r : ℝ} (h : w.Far i r) (hs : s ≤ r) : w.Far i s :=
  fun b h₁ h₂ t ht => (add_le_add_right hs _).trans (h b h₁ h₂ t ht)

/-- Mono. -/
theorem Clearance.mono {s r : ℝ} (h : w.Clearance r) (hs : s ≤ r) : w.Clearance s :=
  ⟨hs.trans h.1,hs.trans h.2.1,h.2.2.1.mono hs,h.2.2.2.mono hs⟩

/-- Complement of the bad cylinders.
Every regular orbit with this lifted word up to translation must pass the test. -/
def Pass (w : Orbit T) (β : ℝ) (n : ℕ) : Prop :=
  ∀ u : Orbit T, Agree w u (Icc (-(n:ℤ)) n) → u.Clearance (exp (-β*n))

/-- All tests and the central cylinder in the rectangle definition.
The reference orbit supplies the prescribed central word. -/
def Good (w : Orbit T) (β : ℝ) (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → ∀ i : ℤ, |i| ≤ 4*(n:ℤ) → (w.shift i).Pass β n

/-- Membership in a tested cylinder. -/
def InQ (w u : Orbit T) (β : ℝ) (n₀ N : ℕ) : Prop :=
  Agree w u (Icc (-(N:ℤ)) N) ∧ w.Good β n₀

/-- A shorter passing word suffices. -/
theorem Pass.extend (h : w.Pass β m) (hβ : 0 ≤ β) (hm : m ≤ n)
    (ha : Agree w u (Icc (-(m:ℤ)) m)) : u.Pass β n := by
  intro v hv
  refine (h v (ha.trans (hv.mono ?_))).mono (exp_le_exp.mpr ?_)
  · intro i hi
    simp only [mem_Icc] at *
    omega
  exact mul_le_mul_of_nonpos_left (by exact_mod_cast hm) (neg_nonpos.mpr hβ)

/-- Uniform clearance for every tested orbit.
The prefactor depends on the first tested radius and the exponent alone. -/
theorem Good.clearance (h : w.Good β n₀) (hβ : 0 ≤ β) (i : ℤ) :
    (w.shift i).Clearance (exp (-β*(n₀+1)) * exp (-β*|(i:ℝ)|)) := by
  let n := n₀ + i.natAbs
  have hh := h n (by unfold n; omega) i (by rw [abs_le]; unfold n; omega) _ (.refl _ _)
  rw [← exp_add,← mul_add]
  apply hh.mono
  apply exp_le_exp.mpr
  refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hβ)
  unfold n
  rw [Nat.cast_add,← Int.cast_natCast i.natAbs,Int.natCast_natAbs,Int.cast_abs]
  exact add_le_add_left (le_add_of_nonneg_right zero_le_one) _

end Flows.Billiards3D.Section.Orbit

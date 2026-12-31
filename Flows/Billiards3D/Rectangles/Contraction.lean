import Flows.Billiards3D.Rectangles.Clauses
import Flows.Billiards3D.Exchange.Metric

/-! # Alignment and contraction in the section metric -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
  {S : Projection T M} {w u : Orbit T} {A : Set ℤ} {i : ℤ} {β C lam : ℝ} {n₀ : ℕ}

/-- Orbit point. -/
theorem Block.orbit_point (Q : Block S) (p : Q.I × Q.J) :
    (Q.orbitAt p).point S 0 = Q.point p :=
  orbit_zero S _

/-- The clearance tests imply the cosine lower bound. -/
theorem Orbit.Good.cosines (h : w.Good β n₀) (hb : 0 ≤ β) (u : Orbit T) (A : Set ℤ) :
    Cosines w u A β (exp (-β*(n₀+1))) := by
  intro i _
  have he : exp (-β*(n₀+1)) * exp (-β*|(i:ℝ)|) ≤ w.cosine i := by
    rw [cosine,normal,real_inner_smul_right,← div_eq_inv_mul]
    have hs := (h.clearance hb i).2.1
    change exp (-β*(n₀+1)) * exp (-β*|(i:ℝ)|) ≤ ⟪w.v (i+0),w.radial (i+0)⟫ / w.radius (i+0) at hs
    rwa [add_zero] at hs
  exact he.trans (le_add_of_nonneg_right (u.cosine_pos i).le)

/-- Bound shift. -/
theorem bound_shift (hT : T.FiniteHorizon) (S : Projection T M)
    {x R : ℝ} (ha : Agree w u A) (hi : i ∈ A)
    (hx : ‖dq w u i‖ + ‖dv w u i‖ + |x| ≤ R) :
    dist (w.point S i) (u.point S i) + |x| ≤ (1+offset T)*R := by
  have hs := mul_le_mul_of_nonneg_left hx (by have := offset_pos hT; positivity :
    0 ≤ 1+offset T)
  linarith only [ha.projected hi hT S,hs,mul_nonneg (offset_pos hT).le (abs_nonneg x)]

/-- Q2 for all blocks satisfying the product and clearance tests.
The bound precedes the choice of the central itinerary and return spacing. -/
theorem PairRates.contraction (h : PairRates T C lam) (hT : T.FiniteHorizon)
    (S : Projection T M) (n₀ : ℕ) (hb : 0 ≤ β) (hb' : β ≤ lam) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ Q : Block S, ∀ H L, Q.Q1 H L →
      (∀ p, (Q.orbitAt p).Good β n₀) → Q.Q2 (lam/2) K := by
  obtain ⟨B,hB⟩ := h.alignment (exp_pos (-β*(n₀+1)))
  have ht := hB β hb'
  obtain ⟨R,hR,hr⟩ := projected_lower (M := M) hT
  let K := (1+offset T)*B*R
  have hp := offset_pos hT
  have hb₀ := ht.one
  have hk : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right hp.le) hb₀) hR
  refine ⟨K,hk,fun Q H L hQ hg => ?_⟩
  have hu (p q : Q.I × Q.J) (n : ℕ) :
      (1+offset T) * (B * exp (-(lam/2)*n) * ‖dq (Q.orbitAt p) (Q.orbitAt q) 0‖) ≤
        K * exp (-(lam/2)*n) * dist (Q.point p) (Q.point q) := by
    have hy := hr S (Q.orbitAt p) (Q.orbitAt q) 0
    rw [Q.orbit_point,Q.orbit_point] at hy
    have hb₁ := zero_le_one.trans hb₀
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ B * exp (-(lam/2)*n)))
      (by positivity : 0 ≤ 1+offset T)).trans_eq (by unfold K; ring)
  constructor
  · intro x y v
    have hf := hQ.1 x y v
    obtain ⟨hs,he,_⟩ := ht.future _ _ hf ((hg _).cosines hb _ _)
    exact ⟨hs,fun n => (bound_shift hT S hf (by simp) (he n)).trans (hu _ _ n)⟩
  intro y x z
  have hf := hQ.2.1 y x z
  obtain ⟨hs,he,_⟩ := ht.past _ _ hf ((hg _).cosines hb _ _)
  exact ⟨hs,fun n => (bound_shift hT S hf (by simp) (he n)).trans (hu _ _ n)⟩

/-- Q5, diameter of a prescribed word. -/
theorem PairRates.diameter (h : PairRates T C lam) (hT : T.FiniteHorizon)
    (S : Projection T M) (n : ℕ) (z z' : regular S)
    (ha : Agree (orbit S z) (orbit S z') (Icc (-(n:ℤ)) n)) :
    dist z.val z'.val ≤ ((1+offset T)*(2*C)) * exp (-lam*n) := by
  have hx := h.interval _ _ _ 0 _ (by omega) (by omega) ha
  simp only [Int.cast_zero,Int.cast_neg,Int.cast_natCast,zero_sub,neg_neg,sub_zero] at hx
  have he := ha.projected (by simp : (0:ℤ) ∈ Icc (-(n:ℤ)) n) hT S
  rw [orbit_zero,orbit_zero] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hx (by have := offset_pos hT; positivity)).trans_eq
    (by ring))

end Flows.Billiards3D.Section
end

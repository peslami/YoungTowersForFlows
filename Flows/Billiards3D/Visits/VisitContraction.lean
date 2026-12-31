import Flows.Billiards3D.Exchange.Coded

/-! # VisitContraction -/

open Billiard3D Real Set
noncomputable section
namespace Flows.Billiards3D.Section
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {β C lam : ℝ}

/-- Apply the alignment estimate directly to the two
halves of each coded word. No density estimate is needed here. -/
theorem PairRates.coded_contraction (hp : PairRates T C lam) (hT : T.FiniteHorizon)
    (S : Projection T M) (n₀ : ℕ) (hb : β ≤ lam) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {z : Orbit T} {N : ℕ} (d : Coded S z β n₀ N C lam),
      d.block.Q2 (lam/2) K := by
  obtain ⟨B,hB⟩ := hp.alignment (exp_pos (-β*(n₀+1)))
  have ht := hB β hb
  obtain ⟨R,hR,hr⟩ := projected_lower (M := M) hT
  let K := (1+offset T)*B*R
  have hb₁ := ht.one
  have hf := offset_pos hT
  have hk : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hf.le) hb₁) hR
  refine ⟨K,hk,?_⟩
  intro z N d
  have aux (p q : d.block.I × d.block.J) (n : ℕ) :
      (1+offset T)*(B*exp (-(lam/2)*n)*‖dq (d.block.orbitAt p) (d.block.orbitAt q) 0‖) ≤
      K*exp (-(lam/2)*n)*dist (d.block.point p) (d.block.point q) := by
    have hx := hr S (d.block.orbitAt p) (d.block.orbitAt q) 0
    rw [Block.orbit_point,Block.orbit_point] at hx
    have ht' : 0 < B := zero_lt_one.trans_le hb₁
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx
      (by positivity : 0 ≤ B*exp (-(lam/2)*n))) (by positivity : 0 ≤ 1+offset T)).trans_eq
      (by unfold K; ring)
  constructor
  · intro x y v
    have ha := (d.same_first (x,y) (x,v)).mp rfl
    obtain ⟨hs,he,_⟩ := ht.future _ _ ha ((d.inQ _).2.cosines d.exponent _ _)
    exact ⟨hs,fun n => (bound_shift hT S ha (by simp) (he n)).trans (aux _ _ n)⟩
  intro y x x'
  have ha := (d.same_second (x,y) (x',y)).mp rfl
  obtain ⟨hs,he,_⟩ := ht.past _ _ ha ((d.inQ _).2.cosines d.exponent _ _)
  exact ⟨hs,fun n => (bound_shift hT S ha (by simp) (he n)).trans (aux _ _ n)⟩

end Flows.Billiards3D.Section

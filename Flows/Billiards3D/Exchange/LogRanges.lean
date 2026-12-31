import Flows.Billiards3D.Exchange.LogDecay

/-! # Summable incidence errors for finite exchanges -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {d : Control T} {D β e a : ℝ} {w u : Orbit T} {i : ℤ} {N k n : ℕ}

/-- Summed error bound at a distance of k collisions. -/
def envelope (D a : ℝ) (k : ℕ) :=
  D * (1-exp (-a))⁻¹ * exp (-a*k)

/-- Sum decay. -/
theorem sum_decay (ha : 0 < a) (hD : 0 < D) {f : ℕ → ℝ}
    (hf : ∀ j ≤ n, f j ≤ D * exp (-a*((k:ℝ)+j))) :
    ∑ j ∈ Finset.range (n+1), f j ≤ envelope D a k := by
  have hs := hasSum_geometric_of_lt_one (exp_pos (-a)).le (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have ht := hs.mul_left (D * exp (-a*k))
  refine (Finset.sum_le_sum (g := fun j => D * exp (-a*k) * exp (-a)^j)
    (fun j hj => ?_)).trans ((ht.summable.sum_le_tsum _ (fun j _ => by positivity)).trans ?_)
  · rw [← exp_nat_mul,mul_assoc,← exp_add,show -a*k+j*(-a) = -a*((k:ℝ)+j) by ring]
    exact hf j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [ht.tsum_eq,envelope,mul_right_comm]

/-- Sum decay reverse. -/
theorem sum_decay_reverse (ha : 0 < a) (hD : 0 < D) {f : ℕ → ℝ}
    (hf : ∀ j ≤ n, f j ≤ D * exp (-a*((k:ℝ)+(n-j:ℕ)))) :
    ∑ j ∈ Finset.range (n+1), f j ≤ envelope D a k := by
  rw [← Finset.sum_range_reflect]
  apply sum_decay ha hD
  intro j hj
  simpa only [show n-(n+1-1-j) = j by omega] using hf (n+1-1-j) (by omega)

/-- Sum weighted. -/
theorem sum_weighted (d : Control T) (w u : Orbit T) (i : ℤ) (n : ℕ) :
    weighted d w u (i+n) n ≤ ∑ j ∈ Finset.range (n+1), cost w u (i+j) := by
  rw [weighted,← Finset.sum_range_reflect (fun j => cost w u (i+j))]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [show i+↑(n+1-1-j) = i+n-j by omega]
  exact mul_le_of_le_one_left (cost_nonneg _ _ _)
    (pow_le_one₀ (factor_pos d).le (factor_lt d).le)

/-- The two endpoint positions for a finite exchange.
For the comparison on the left use the common word up to index 4k.
On the right the common word starts at zero. -/
structure LeftEnd (w u : Orbit T) (β e : ℝ) (k n : ℕ) : Prop where
  balls : Agree w u (Icc (-(n:ℤ)) (4*k))
  start : dq w u (-(n:ℤ)) = 0
  incidence : ∀ i : ℤ, e * exp (-β*|(i:ℝ)|) ≤ w.cosine i

/-- Right end. -/
structure RightEnd (w u : Orbit T) (β e : ℝ) (n : ℕ) : Prop where
  balls : Agree w u (Icc 0 n)
  finish : dq w u n = 0
  incidence : ∀ i : ℤ, e * exp (-β*|(i:ℝ)|) ≤ w.cosine i

variable (h : TerminalDecay T β e a D N) (ha : 0 < a) (hD : 0 < D) (hN : N ≤ k) (hk : 0 < k)
include h ha hD hN hk

/-- Left sum and the backward comparison at the split. -/
theorem left_sum (hl : LeftEnd w u β e k n) (d : Control T) :
    (∑ j ∈ Finset.range (n+2*k+1), cost w u (-(n:ℤ)+j)) ≤ envelope D a k ∧
      weighted d w.rev u.rev (-(2*k)) k ≤ envelope D a k := by
  have hl' (i : ℤ) (hi : -(n:ℤ) ≤ i) (hj : i ≤ 3*(k:ℤ)) :=
    h w u (-(n:ℤ)) i (4*k) hl.balls hl.start hi (by omega) (by omega)
      (by rw [abs_le]; omega) (hl.incidence i)
  constructor
  · apply sum_decay_reverse ha hD
    intro j hj
    refine (hl' (-(n:ℤ)+j) (by omega) (by omega)).1.trans ?_
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha.le)
    exact_mod_cast (show (k:ℤ)+↑(n+2*k-j) ≤ 4*(k:ℤ)-(-(n:ℤ)+j) by omega)
  rw [weighted]
  apply sum_decay_reverse ha hD
  intro j hj
  rw [show -(2*(k:ℤ))-j = -(2*(k:ℤ)+j) by omega]
  refine (mul_le_of_le_one_left (cost_nonneg _ _ _)
    (pow_le_one₀ (factor_pos d).le (factor_lt d).le)).trans ?_
  refine (hl' (2*k+j) (by omega) (by omega)).2.trans ?_
  apply mul_le_mul_of_nonneg_left _ hD.le
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha.le)
  exact_mod_cast (show (k:ℤ)+↑(k-j) ≤ 4*(k:ℤ)-(2*(k:ℤ)+j) by omega)

/-- Right sum, including the last collision. -/
theorem right_sum (hr : RightEnd w u β e n) (hn : 2*k ≤ n) :
    (∑ j ∈ Finset.range (n-2*k+1), cost w u (2*(k:ℤ)+j)) ≤ envelope D a k := by
  apply sum_decay ha hD
  intro j hj
  let i : ℤ := 2*k+j
  have hu : Agree w.rev u.rev (Icc (-(n:ℤ)) 0) :=
    hr.balls.rev (by intro i hi; rw [mem_Icc] at hi ⊢; omega)
  have hq : dq w.rev u.rev (-(n:ℤ)) = 0 := by rw [dq_rev,neg_neg,hr.finish]
  have hc : e * exp (-β*|((-i:ℤ):ℝ)|) ≤ w.rev.cosine (-i) := by
    rw [w.cosine_rev,neg_neg,Int.cast_neg,abs_neg]
    exact hr.incidence i
  have ht := (h w.rev u.rev (-(n:ℤ)) (-i) 0 hu hq (by unfold i; omega)
    (by unfold i; omega) (by unfold i; omega) (by rw [abs_le]; unfold i; omega) hc).2
  rw [Orbit.rev_rev,Orbit.rev_rev,neg_neg] at ht
  refine ht.trans ?_
  apply mul_le_mul_of_nonneg_left _ hD.le
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha.le)
  exact_mod_cast (show (k:ℤ)+j ≤ (0:ℤ)-(-i) by unfold i; omega)
end Flows.Billiards3D.Section.Curvature

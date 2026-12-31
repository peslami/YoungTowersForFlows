module

public import Flows.Anosov.RelativeMotion.RelativeGiven
public import Flows.Anosov.RelativeMotion.RelativeVerticalLimit

/-! # Uniform control of the initial block -/

@[expose] public section
open Set Real Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Box A} {T : Chain A} {V : Volume M}
    {q B ε δ x y l l' : ℝ} {I J : Set ℝ} {W : ℝ → ℝ → ℝ}

/-- Geometric remainder.
Apply the Jacobian growth bound term by term. -/
theorem growing_tail (K : ℝ) (hq : 0 ≤ q) (he : q * exp (2*δ) < 1)
    (hε : 0 < ε) (B : ℝ) :
    ∀ᶠ m in atTop, ∀ n ≥ m, ∀ j : ℕ → ℝ, (∀ i, 0 < j i) →
      (∀ i ≤ n, j i ≤ B * exp (2*δ*i)) →
      K * (∑ i ∈ Finset.Ico m (n+1), q^i*j i) < ε := by
  have hs := summable_geometric_of_lt_one (mul_nonneg hq (exp_pos _).le) he
  filter_upwards [finite_tail (hs.mul_left B) |K| hε] with m hm
  intro n hn j hj hg
  have hp : 0 ≤ ∑ i ∈ Finset.Ico m (n+1), q^i*j i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (pow_nonneg hq _) (hj i).le)
  refine lt_of_le_of_lt (mul_le_mul (le_abs_self _) (Finset.sum_le_sum ?_) hp (abs_nonneg _))
    (hm n hn)
  intro i hi
  have hu := hg i (Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2)
  refine (mul_le_mul_of_nonneg_left hu (pow_nonneg hq i)).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,mul_comm (i:ℝ) (2*δ)]
  ring

/-- Initial block approximation.
Compare the vertical increment with a fixed finite sum along the witness disks. -/
theorem Nearby.approx (h : Nearby P U T x J l l') (g : Reference A V) (H : ℝ)
    (hW : Limit P.s U I J y P.r P.D P.B P.q W) (hy : y ∈ J)
    (he : P.q * exp (2*δ) < 1) (hε : 0 < ε) (B : ℝ) :
    ∀ᶠ m in atTop, ∃ e > 0, ∀ a ∈ ball x e, ∀ b : ℝ, b-a < e →
    Icc a b ⊆ ball (0:ℝ) U.r →
    ∀ n (R : Slice U n P.r) (S : Itinerary A n), R.Tracks P.s S →
      Reached (P := P) R S a b l → J ⊆ R.J →
    ∀ u ∈ Icc a b, u ∈ I → ∀ τ : ℝ, |τ| ≤ H →
      (∀ i : ℕ, i ≤ n → g.jac i (A.act τ (disk U.b (u,y))) ≤ B * exp (2*δ*i)) →
    ∀ z ∈ J, dist (removed U (W u) y a b z / (b-a))
      ((∫ v in a..b, T.block (W u) y m (v,z)) / (b-a)) < ε := by
  obtain ⟨G,hG,hg⟩ := P.at_reference g H
  filter_upwards [growing_tail (P.tail G l') P.positive.le he hε B] with m hm
  obtain ⟨e,he',he''⟩ := h m
  refine ⟨e,he',?_⟩
  intro a ha b hw hi n R S hs hr hj u hu hu' τ hτ hb z hz
  obtain ⟨k,hk,hk',D,hd,R',hs',hi',hj',hr'⟩ := he'' a ha b hw hi n R S hs hr hj
  have ht := hg U I J y W hW hy u hu' τ hτ k R' (D.cut k) hs' (hi'.ge hu) hj'.ge
  have ho : OrdConnected R'.I := by rw [hi']; exact ordConnected_Icc
  have hp := sub_pos.mpr hr.order
  have hf := ht.tail_bound hr' hk.le ho (hr'.inside (left_mem_Icc.mpr hr.order.le))
    (hr'.inside (right_mem_Icc.mpr hr.order.le)) hz (abs_of_pos hp)
  have hf' := hm k hk.le _ ht.positive (fun i hi => hb i (hi.trans hk'))
  have heq : ∀ i, term (D.cut k) i = term (D.cut 0) i := D.prefix k 0
  simp only [heq] at hf
  rw [hd.block_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  exact hf.trans_lt (mul_lt_mul_of_pos_right hf' hp)

end Flows.Anosov.Relative

module

public import Flows.Anosov.RelativeMotion.RelativeArcDerivativeAE
public import Flows.Anosov.Visits.VisitsFiniteShift

/-! # Comparison of two series tails -/

@[expose] public section
open Set Metric Real Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Relative
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {n m : ℕ}

/-- Splitting a tail.
Compare the terms up to the split and the remaining sum separately. -/
theorem split_tail {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hp : ∀ i, 0 ≤ g i) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : ∀ i < n, f i ≤ C * g i) (hb : ∑' i, f (i+n) ≤ D * g n) (hm : m ≤ n) :
    ∑' i, f (i+m) ≤ (C+D) * ∑' i, g (i+m) := by
  have hs := (summable_nat_add_iff m).2 hf
  have ht := (summable_nat_add_iff m).2 hg
  have hx : g n ≤ ∑' i, g (i+m) := by
    simpa only [Nat.sub_add_cancel hm] using ht.le_tsum (n-m) (fun i _ => hp _)
  rw [← hs.sum_add_tsum_nat_add (n-m),add_mul]
  simp only [Nat.add_assoc,Nat.sub_add_cancel hm]
  apply add_le_add _ (hb.trans (mul_le_mul_of_nonneg_left hx hD))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (ht.sum_le_tsum (Finset.range (n-m)) (fun i _ => hp _)) hC)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => ha _ (by have := Finset.mem_range.mp hi; omega)

/-- Terminal series.
Control the remaining sum by the discounted integral at the terminal time. -/
theorem terminal_series (h : Reference A V)
    (hd : ∀ p, DifferentiableAt ℝ (fun t => log (h.jac t p)) 0)
    (hc : Continuous (divergence h)) (δ C : ℝ) (hC : 0 ≤ C) :
    ∃ D ≥ 0, ∀ p : M, ∀ n : ℕ,
      improper A (signed (divergence h) δ true) (A.act n p) ≤ ENNReal.ofReal C →
      improper A (signed (divergence h) δ true) p ≠ ∞ ∧
      ∀ q ∈ Icc (0:ℝ) (exp (-δ)),
        (∑' i : ℕ, q^(i+n) * h.jac (↑(i+n:ℕ)) p) ≤ D * (q^n * h.jac n p) := by
  let := A.compact
  let F := signed (divergence h) δ true
  have hf : Continuous F := hc.sub continuous_const
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hb (x) : |F x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x (mem_univ x)
  refine ⟨exp B * C,by positivity,?_⟩
  intro p n hn
  have hi := (hn.trans_lt ENNReal.ofReal_lt_top).ne
  have hh := (finite_shift A hf hb n p).mp hi
  refine ⟨hh,?_⟩
  intro q hq
  obtain ⟨hs,he⟩ := jac_series h hd hc (δ := δ) hb hi
  have hg := (jac_growth h hd hc hi).2 q hq
  have hu : (∑' i : ℕ, q^i * h.jac i (A.act n p)) ≤ exp B * C := by
    refine (hg.tsum_le_tsum ?_ hs).trans (he.trans (mul_le_mul_of_nonneg_left
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq (ENNReal.toReal_ofReal hC))
      (exp_pos _).le))
    intro i
    apply mul_le_mul_of_nonneg_right _ (h.jac_pos _ _).le
    rw [mul_comm (-δ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ hq.1 hq.2 _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu
    (mul_nonneg (pow_nonneg hq.1 n) (h.jac_pos _ _).le))
  rw [← tsum_mul_right]
  apply le_of_eq
  apply tsum_congr
  intro i
  rw [Nat.cast_add,h.jac_add,pow_add]
  ring

end Flows.Anosov.Relative

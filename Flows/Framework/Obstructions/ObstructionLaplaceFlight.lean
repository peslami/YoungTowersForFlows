module

public import Flows.Framework.Obstructions.ObstructionLaplace

/-! # The height factors in the Laplace integral -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Tower
variable {P : Type*} [MeasurableSpace P] (D : Suspension P)
    {χ : ℝ → ℝ} {z : ℂ} {F G : P → ℂ}

/-- Contribution before the first return.
The ordering of the two heights is part of the coefficient. -/
def initialWeight (χ : ℝ → ℝ) (z : ℂ) (s : ℝ) :=
  ∫ v : ℝ, Complex.exp (-z * ↑(v-s)) * orderedHeights χ (s,v)

/-- No completed return.
For a nonzero terminal test, the two heights belong to the first roof. -/
theorem flight_zero (h : Cutoff χ D.c) {p : P} {s : ℝ}
    (hs : (p,s) ∈ region D.r) (F G : P → ℂ) (z : ℂ) :
    (∫ t in countSet D p s 0, flight D χ F G z (p,s) t) =
      initialWeight χ z s * (F p * G p) := by
  rw [← integral_indicator (countSet_measurable D p s 0),initialWeight,← integral_mul_const]
  conv_rhs => rw [← integral_add_right_eq_self _ s]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  dsimp only
  by_cases ht : t ∈ countSet D p s 0
  · have hev := D.advance_count hs ht.1
    change D.flow.act t (p,s) =
      (D.R^[D.count p (s+t)] p,s+t - elapsed D.R D.r (D.count p (s+t)) p) at hev
    rw [ht.2,iterate_zero_apply,elapsed,sub_zero] at hev
    rw [indicator_of_mem ht,flight,hev,orderedHeights,indicator_of_mem
      (show (s,t+s) ∈ {q : ℝ × ℝ | q.1 ≤ q.2} from le_add_of_nonneg_left ht.1)]
    simp only [test,add_sub_cancel_right,add_comm s t]
    ring
  rw [indicator_of_notMem ht,orderedHeights]
  by_cases hv : s ≤ t+s
  · have hn : χ (t+s) = 0 := by
      by_contra hh
      have hu := h.inside hh
      apply ht
      refine countSet_mem D hs.1 (by linarith) ?_
      rw [elapsed,sub_zero,add_comm]
      exact ⟨hu.1.le,hu.2⟩
    simp [indicator,hv,hn]
  simp [indicator,hv]

/-- Coefficient after a positive number of returns.
The first term has one completed return. -/
def arrivalTerm (R : P → P) (r : P → ℝ) (F G : P → ℂ) (z : ℂ) (n : ℕ) (p : P) :=
  F p * Complex.exp (-z * elapsed R r (n+1) p) * G (R^[n+1] p)

/-- Positive number of returns.
For every terminal height in the support, the corresponding elapsed time is positive. -/
theorem flight_succ (h : Cutoff χ D.c) {p : P} {s : ℝ}
    (hs : (p,s) ∈ region D.r) (F G : P → ℂ) (z : ℂ) (n : ℕ) :
    (∫ t in countSet D p s (n+1), flight D χ F G z (p,s) t) =
      cutoffTransform χ z * (Complex.exp (-(-z) * s) * χ s) *
        arrivalTerm D.R D.r F G z n p := by
  let a := elapsed D.R D.r (n+1) p
  have ha : s < a := by
    have hu : s < D.r p := hs.2
    exact hu.trans_le (by simpa [a,elapsed] using
      (D.elapsed_strict p).monotone (show 1 ≤ n+1 by omega))
  rw [← integral_indicator (countSet_measurable D p s (n+1)),cutoffTransform,
    ← integral_mul_const,← integral_mul_const]
  conv_rhs => rw [← integral_add_right_eq_self _ (s-a)]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  dsimp only
  have ht : t+(s-a) = s+t-elapsed D.R D.r (n+1) p := by unfold a; ring
  rw [ht]
  by_cases hv : t ∈ countSet D p s (n+1)
  · have hev := D.advance_count hs hv.1
    change D.flow.act t (p,s) =
      (D.R^[D.count p (s+t)] p,s+t - elapsed D.R D.r (D.count p (s+t)) p) at hev
    rw [hv.2] at hev
    rw [indicator_of_mem hv,flight,hev]
    simp only [test,arrivalTerm]
    conv_lhs =>
      rw [show -z * t = -z * ↑(s+t-elapsed D.R D.r (n+1) p) +
        -(-z)*s + -z * elapsed D.R D.r (n+1) p by push_cast; ring,Complex.exp_add,Complex.exp_add]
    ring
  have hn : χ (s+t-elapsed D.R D.r (n+1) p) = 0 := by
    by_contra hh
    have hu := h.inside hh
    have ht' : 0 < s+t-a := hu.1
    exact hv (countSet_mem D hs.1 (by linarith) ⟨hu.1.le,hu.2⟩)
  rw [indicator_of_notMem hv,hn]
  simp

/-- Integral at one initial height.
After the first return the same terminal height factor occurs in every summand. -/
theorem flight_integral (h : Cutoff χ D.c) (hf : ∀ p, ‖F p‖ ≤ 1) (hG : Measurable G)
    (hg : ∀ p, ‖G p‖ ≤ 1) (hz : 0 < z.re) {p : P} {s : ℝ} (hs : (p,s) ∈ region D.r) :
    (∫ t in Ici (0 : ℝ), flight D χ F G z (p,s) t) =
      initialWeight χ z s * (F p * G p) +
      cutoffTransform χ z * (Complex.exp (-(-z) * s) * χ s) *
        ∑' n, arrivalTerm D.R D.r F G z n p := by
  have hu := countSet_sum D p s (integrable_flight D h hf hG hg hz (p,s))
  rw [← hu.tsum_eq,hu.summable.tsum_eq_zero_add,flight_zero D h hs]
  simp_rw [flight_succ D h hs,tsum_mul_left]

end
end Flows.Framework.YoungStructure.Obstruction

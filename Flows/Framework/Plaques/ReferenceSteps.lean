module

public import Flows.Framework.Plaques.ReferenceDecay

/-! # Short time increments of the reference observation -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι}
    {u : Profile X Y} {g : M → ℝ} {r : (M → ℝ) → ℝ → ℝ}
    {K R α L β C P d c q t s J : ℝ}

/-- Accumulated change.
Move backward in steps of length at most one half. Each intermediate
time is at least the final time, so one exponential bounds all steps. -/
theorem reference_steps {w : ℝ → ℝ} (hd : 0 < d) (hc : 0 ≤ C)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → b ≤ 1/2 →
      |w (a+b) - w a| ≤ C * Real.exp (-d*a))
    (n : ℕ) (hs : 0 ≤ s) (ht : s ≤ t) (hn : s ≤ (n:ℝ)/2) :
    |w (t-s) - w t| ≤ n * (C * Real.exp (-d*(t-s))) := by
  induction n generalizing s t with
  | zero =>
    simp only [Nat.cast_zero,zero_div] at hn
    simp [le_antisymm hn hs]
  | succ n ih =>
    let b := min s (1/2)
    have hb := min_le_left s ((1:ℝ)/2)
    have hb' := min_le_right s ((1:ℝ)/2)
    have hp : 0 ≤ b := le_min hs (by norm_num)
    have hl : s-b ≤ (n:ℝ)/2 := by
      rw [Nat.cast_succ] at hn
      unfold b
      rcases le_total s (1/2) with he | he
      · rw [min_eq_left he,sub_self]; positivity
      rw [min_eq_right he]; linarith
    have hi := ih (s := s-b) (t := t-b) (sub_nonneg.mpr hb)
      (by linarith) hl
    rw [show t-b-(s-b) = t-s by ring] at hi
    have hj := h (t-b) b (sub_nonneg.mpr (hb.trans ht)) hp hb'
    rw [sub_add_cancel,abs_sub_comm] at hj
    have he : Real.exp (-d*(t-b)) ≤ Real.exp (-d*(t-s)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by unfold b; linarith : t-s ≤ t-b) (by linarith))
    refine (abs_sub_le _ (w (t-b)) _).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add hi (hj.trans (mul_le_mul_of_nonneg_left he hc))

/-- Linear cost of a time shift.
Round up twice the delay to include the final partial step. -/
theorem reference_shift {w : ℝ → ℝ} (hd : 0 < d) (hc : 0 ≤ C)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → b ≤ 1/2 →
      |w (a+b) - w a| ≤ C * Real.exp (-d*a))
    (hs : 0 ≤ s) (ht : s ≤ t) :
    |w (t-s) - w t| ≤ 2*C*(1+s)*Real.exp (-d*(t-s)) := by
  refine (reference_steps hd hc h ⌈2*s⌉₊ hs ht (by linarith [Nat.le_ceil (2*s)])).trans ?_
  have he : (⌈2*s⌉₊ : ℝ) ≤ 2*(1+s) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*s by positivity)]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ C*Real.exp (-d*(t-s)))).trans_eq ?_
  ring

end Flows.Framework

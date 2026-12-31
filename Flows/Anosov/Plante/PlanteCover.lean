module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith

/-! # Covering large times by two ranges of increments -/

@[expose] public section
open Set Filter
noncomputable section
namespace Flows.Anosov.Circulation.Plante
variable {B : ℝ → Prop} {T a b c d ε : ℝ}

/-- Two time increments.
At each attainable time allow a short and a long increment in two disjoint intervals. -/
structure Steps (B : ℝ → Prop) (T a b c d ε : ℝ) : Prop where
  positive : 0 < a
  first : a ≤ b
  gap : b < c
  last : c ≤ d
  size : d-a ≤ ε
  start : B T
  short : ∀ t, T ≤ t → B t → ∃ u, B u ∧ t+a ≤ u ∧ u ≤ t+b
  long : ∀ t, T ≤ t → B t → ∃ v, B v ∧ t+c ≤ v ∧ v ≤ t+d



/-- One step of approximation.
Choose the increment that keeps the error within tolerance. -/
theorem Steps.advance (h : Steps B T a b c d ε) {s r t : ℝ}
    (ht : T ≤ t) (hb : B t) (hr : |t-r| ≤ ε)
    (hs : r+b ≤ s) (hs' : s ≤ r+c) :
    ∃ y, T ≤ y ∧ B y ∧ |y-s| ≤ ε := by
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  by_cases h₁ : s ≤ t+b
  · obtain ⟨y,hy,hy',hy''⟩ := h.short t ht hb
    refine ⟨y,by linarith [h.positive],hy,abs_le.mpr ⟨?_,?_⟩⟩
    · linarith [h.size,h.gap,h.last]
    · linarith
  obtain ⟨y,hy,hy',hy''⟩ := h.long t ht hb
  refine ⟨y,by linarith [h.positive,h.first,h.gap],hy,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith
  · linarith [h.size,h.first]

/-- Interval covered after a fixed number of steps.
Iterate the choice of increments. -/
theorem Steps.interval (h : Steps B T a b c d ε) (n : ℕ) (s : ℝ)
    (hs : T+n*b ≤ s) (hs' : s ≤ T+n*c) :
    ∃ y, T ≤ y ∧ B y ∧ |y-s| ≤ ε := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hs hs'
    refine ⟨T,le_rfl,h.start,?_⟩
    rw [hs.antisymm hs',sub_self,abs_zero]
    linarith [h.first,h.gap,h.last,h.size]
  | succ n ih =>
    rw [Nat.cast_succ] at hs hs'
    let r := max (T+n*b) (s-c)
    have h₁ : r ≤ T+n*c := max_le (by
      linarith [mul_le_mul_of_nonneg_left h.gap.le (Nat.cast_nonneg (α := ℝ) n)])
      (by linarith)
    obtain ⟨t,ht,hb,hr⟩ := ih r (le_max_left _ _) h₁
    refine h.advance ht hb hr ?_ ?_
    · rw [← le_sub_iff_add_le]
      exact max_le (by linarith) (by linarith [h.gap])
    exact sub_le_iff_le_add.mp (le_max_right _ _)

/-- Coverage of all large times.
Consecutive intervals eventually overlap because the two ranges are separated. -/
theorem Steps.cover (h : Steps B T a b c d ε) :
    ∀ᶠ s in atTop, ∃ y, B y ∧ |y-s| ≤ ε := by
  have hb : 0 < b := h.positive.trans_le h.first
  obtain ⟨N,hN⟩ := exists_nat_gt (b/(c-b))
  filter_upwards [eventually_ge_atTop (T+N*b)] with s hs
  let n := ⌊(s-T)/b⌋₊
  have hn : N ≤ n := Nat.le_floor ((le_div_iff₀ hb).mpr (by linarith))
  have hl := (le_div_iff₀ hb).mp (Nat.floor_le (by
    exact div_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg N) hb.le]) hb.le :
      0 ≤ (s-T)/b))
  have hu := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one ((s-T)/b))
  have h₀ : b < n*(c-b) := (div_lt_iff₀ (sub_pos.mpr h.gap)).mp
    (hN.trans_le (by exact_mod_cast hn))
  change (n:ℝ)*b ≤ _ at hl
  change _ < ((n:ℝ)+1)*b at hu
  obtain ⟨y,_,hy⟩ := h.interval n s (by linarith) (by linarith)
  exact ⟨y,hy⟩


end Flows.Anosov.Circulation.Plante

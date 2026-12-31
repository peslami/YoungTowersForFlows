module

public import ErgodicTheory.NaturalExtension.Cylinders

/-! # Products of branch weights

The first symbol of a word selects the inverse branch applied to the
initial future. Each subsequent factor is evaluated at the future obtained
after the preceding symbols.
-/

@[expose] public section
open MeasureTheory Set PiNat
open scoped ENNReal

namespace Flows.Framework.Past
variable {ι X Y : Type*}

/-- Word weight. This is the mass assigned to
the cylinder with the prescribed initial word at a given future. -/
noncomputable def weight (B : BranchData X Y ι) (q : ι → X → ℝ) :
    List ι → X → ℝ
  | [], _ => 1
  | i :: w, x => q i x * weight B q w (B.inverse i x)

variable (B : BranchData X Y ι) (q : ι → X → ℝ)

/-- Concatenation. The second word starts at the future
reached through the first word. -/
theorem weight_append (w v : List ι) (x : X) :
    weight B q (w ++ v) x = weight B q w x * weight B q v (B.back w x) := by
  induction w generalizing x with
  | nil => simp [weight, BranchData.back]
  | cons i w ih =>
    rw [List.cons_append, weight, ih, weight, mul_assoc]
    rfl

/-- Strict positivity. Every finite word has positive
weight when all one-step weights are positive. -/
theorem weight_pos (hq : ∀ i x, 0 < q i x) (w : List ι) (x : X) :
    0 < weight B q w x := by
  induction w generalizing x with
  | nil => exact zero_lt_one
  | cons i w ih => exact mul_pos (hq i x) (ih _)

/-- Measurable word weights. The future coordinate is
the only variable for a fixed cylinder. -/
theorem weight_measurable [MeasurableSpace X] (hf : ∀ i, Measurable (B.inverse i))
    (hq : ∀ i, Measurable (q i)) (w : List ι) : Measurable (weight B q w) := by
  induction w with
  | nil => exact measurable_const
  | cons i w ih => exact (hq i).mul (ih.comp (hf i))

/-- Extension of a prefix. The next symbol is appended
at the earlier end of the word. -/
theorem word_succ (u : ℕ → ι) (n : ℕ) :
    pastWord u (n+1) = pastWord u n ++ [u n] := by
  unfold pastWord
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

/-- Cylinder recurrence. This is the recursion needed
to construct a measure with these masses. -/
theorem weight_succ (u : ℕ → ι) (n : ℕ) (x : X) :
    weight B q (pastWord u (n+1)) x =
    weight B q (pastWord u n) x * q (u n) (B.back (pastWord u n) x) := by
  rw [word_succ, weight_append, weight, weight, mul_one]

/-- Agreement on an initial cylinder. The word is fixed
when the first n coordinates are prescribed. -/
theorem word_eq {u v : ℕ → ι} {n : ℕ} (h : v ∈ cylinder u n) :
    pastWord v n = pastWord u n :=
  congrArg List.ofFn (funext fun j : Fin n => h _ j.isLt)

/-- Cylinder law. The finite-dimensional equations
specify the measure for every future, including those outside the full
measure set of uniquely defined forward itineraries. -/
def CylinderMass [MeasurableSpace ι] (K : X → Measure (ℕ → ι)) : Prop :=
  ∀ x u n, K x (cylinder u n) = ENNReal.ofReal (weight B q (pastWord u n) x)

end Flows.Framework.Past

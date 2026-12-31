module

public import Flows.Framework.Towers.WordGibbs

/-! # Branches of the grouped return

The stable time is summed along the future orbit. The unstable time
uses the past coordinate produced by the earlier part of the word.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
namespace BranchData

/-- Unstable word time. The first letter acts
after all the letters of the remaining word. -/
def wordTime (B : BranchData X Y ι) : List ι → Y → ℝ
  | [], _ => 0
  | i :: w, y => B.wordTime w y + B.timeU i (B.prefix w y)

/-- Grouped branches. The shift is unchanged
and the two coordinate maps use the same word. -/
def block (B : BranchData X Y ι) (F : X → X) (k : ℕ) : BranchData X Y (Fin k → ι) where
  shift := B.shift
  inverse w := B.back (List.ofFn w)
  stable w := B.prefix (List.ofFn w)
  timeS := elapsed F B.timeS k
  timeU w := B.wordTime (List.ofFn w)

variable {B : BranchData X Y ι}

/-- Measurable past composition. Each prefix is
a finite composition of past maps. -/
theorem prefix_measurable [MeasurableSpace Y] (hb : ∀ i, Measurable (B.stable i))
    (w : List ι) : Measurable (B.prefix w) := by
  induction w with
  | nil => exact measurable_id
  | cons i w ih => exact (hb i).comp ih

/-- Measurable unstable word time. Each summand
uses a measurable prefix. -/
theorem wordTime_measurable [MeasurableSpace Y] (hb : ∀ i, Measurable (B.stable i))
    (ht : ∀ i, Measurable (B.timeU i)) (w : List ι) : Measurable (B.wordTime w) := by
  induction w with
  | nil => exact measurable_const
  | cons i w ih => exact ih.add ((ht i).comp (prefix_measurable hb w))

/-- Contraction of compositions. The factor is
raised to the length of the word. -/
theorem prefix_contract [MetricSpace Y] {lam : ℝ} (h0 : 0 ≤ lam)
    (hb : ∀ i y v, dist (B.stable i y) (B.stable i v) ≤ lam * dist y v)
    (w : List ι) (y v : Y) :
    dist (B.prefix w y) (B.prefix w v) ≤ lam ^ w.length * dist y v := by
  induction w with
  | nil => simp [BranchData.prefix]
  | cons i w ih =>
    rw [List.length_cons,pow_succ',mul_assoc]
    exact (hb i _ _).trans (mul_le_mul_of_nonneg_left ih h0)

end BranchData

/-- Block weights. The letters are read from
the most recent to the earliest departure. -/
noncomputable def blockWeight (B : BranchData X Y ι) (q : ι → X → ℝ)
    (k : ℕ) (w : Fin k → ι) := weight B q (List.ofFn w)

namespace StripLaw
variable [MeasurableSpace X] {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}
    {q : ι → X → ℝ} {μ : Measure X} (g : StripLaw B q F A μ)
include g

/-- Grouped strip law. Every finite block is a
full branch with the original invariant future measure. -/
theorem block [Countable ι] (k : ℕ) :
    StripLaw (B.block F k) (blockWeight B q k) (F^[k]) (blockStrip F A k) μ where
  sets w := g.word_set (List.ofFn w)
  cover := g.block_cover k
  disjoint := g.block_disjoint k
  inverse w := g.back_measurable (List.ofFn w)
  inside w := g.word_inside (List.ofFn w)
  right w x := by simpa only [List.length_ofFn,BranchData.block] using g.word_right (List.ofFn w) x
  left w x hx := by simpa only [List.length_ofFn,BranchData.block] using g.word_left (List.ofFn w) x hx
  invariant := g.invariant.iterate k
  positive w := weight_pos B q g.positive (List.ofFn w)
  measurable w := weight_measurable B q g.inverse g.measurable (List.ofFn w)
  change w := g.word_change (List.ofFn w)

end StripLaw
end Flows.Framework

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Exponentially frequent visits and weights

The initial point counts as the zeroth iterate. All estimates use
the same measure on the space of futures. The weight can depend on
the small parameter, while the two constants are uniform.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Visits
variable {X : Type*}

/-- Weighted visits. The summands use the weight
at the time of the visit. -/
noncomputable def total (F : X → X) (Z : Set X) (w : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  ∑ i ∈ Finset.range n, Z.indicator w (F^[i] x)

/-- Visit count. Give each visit weight one. -/
noncomputable def count (F : X → X) (Z : Set X) := total F Z (fun _ => 1)

/-- Last summand. Extend the time interval by one
iterate on the right. -/
theorem total_succ (F : X → X) (Z : Set X) (w : X → ℝ) (n : ℕ) (x : X) :
    total F Z w (n+1) x = total F Z w n x + Z.indicator w (F^[n] x) :=
  Finset.sum_range_succ _ _

/-- First summand. The remaining visits start at
the next future. -/
theorem count_head (F : X → X) (Z : Set X) (n : ℕ) (x : X) :
    count F Z (n+1) x = count F Z n (F x) + Z.indicator (fun _ => 1) x := by
  unfold count total
  rw [Finset.sum_range_succ']
  rfl

/-- Nonnegative sum. All terms have nonnegative
weights. -/
theorem total_nonneg (F : X → X) (Z : Set X) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (n : ℕ) (x : X) : 0 ≤ total F Z w n x :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun x _ => hw x) _

variable [MeasurableSpace X]

/-- Measurability of counts. Each summand is the
indicator of a measurable preimage. -/
theorem measurable_count {F : X → X} {Z : Set X} (hf : Measurable F)
    (hz : MeasurableSet Z) (n : ℕ) : Measurable (count F Z n) :=
  Finset.measurable_fun_sum (Finset.range n) fun i _ =>
    ((measurable_const (a := (1 : ℝ))).indicator hz).comp (hf.iterate i)

/-- Exponential frequency. The exceptional set
consists of points with strictly fewer than the threshold visits. -/
def Often (F : X → X) (Z : Set X) (ν : Measure X) : Prop :=
  ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ν {x | count F Z n x < a * n} ≤ ENNReal.ofReal (C * Real.exp (-c * n))

/-- Two weight inequalities. A common exceptional
set for all lengths may be removed by countable intersection. -/
def Bounds (F : X → X) (Z : Set X) (ν : Measure X) (C c ε : ℝ) (w : X → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ᵐ x ∂ν,
    w (F^[n] x) ≤ Real.exp (C * ε * n) * w x ∧
    w (F^[n] x) ≤ Real.exp (ε * (C - c * n)) * w x + C * ε * total F Z w n x

/-- Weights for small parameters. The same
constant controls the integral and the growth terms. -/
def Weights (F : X → X) (Z : Set X) (ν : Measure X) : Prop :=
  ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    ∃ w : X → ℝ, Measurable w ∧ (∀ x, 1 ≤ w x) ∧
      (∫⁻ x, ENNReal.ofReal (w x) ∂ν) ≤ ENNReal.ofReal C ∧ Bounds F Z ν C c ε w

end Flows.Framework.Visits

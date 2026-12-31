module

public import Flows.Anosov.Records.RecordsEnlarge
public import Flows.Anosov.Records.RecordsEnds

/-! # Initial growth on a record -/

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace Flows.Anosov.Records
variable {X : Type} {Q : Set X} {n k : ℕ} {x : X}
    {h : ℕ → X → ℝ} {cell : ℕ → X → Set X} {D : ℝ}

open scoped ENNReal
variable {B : X → ℝ≥0∞} {K : ℕ} {δ L b : ℝ} {f : ℕ → X → ℝ}

/-- Initial sample bound.
Take logarithms at one point of the cell. -/
theorem initial_bound (hl : 0 < L) (hb : 0 < b)
    (hi : ∀ x ∈ Q, ∀ i ≤ K*n, ENNReal.ofReal (exp (f i x - δ*i)) ≤ ENNReal.ofReal L * B x)
    (hz : (Q ∩ {x | B x ≤ ENNReal.ofReal b}).Nonempty) :
    ∃ z ∈ Q, ∀ i ≤ K*n, f i z ≤ log (L*b) + δ*i := by
  obtain ⟨z,hz,hz'⟩ := hz
  refine ⟨z,hz,fun i he => ?_⟩
  have h := (hi z hz i he).trans (mul_le_mul_of_nonneg_left hz' bot_le)
  rw [← ENNReal.ofReal_mul hl.le,ENNReal.ofReal_le_ofReal_iff (mul_pos hl hb).le] at h
  exact sub_le_iff_le_add.mp ((Real.le_log_iff_exp_le (mul_pos hl hb)).mpr h)

end Flows.Anosov.Records

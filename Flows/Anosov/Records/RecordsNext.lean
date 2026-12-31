module

public import Flows.Anosov.Records.RecordsTail
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The next record -/

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace Flows.Anosov.Records
variable {X : Type} {Q : Set X} {n k : ℕ} {x : X}
    {h : ℕ → X → ℝ} {cell : ℕ → X → Set X} {D : ℝ}

open Filter Topology
variable [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {C c : ℝ}

/-- Later record.
Count a strictly positive number of elapsed blocks. -/
def Hit (h : ℕ → X → ℝ) (cell : ℕ → X → Set X) (n : ℕ) (x : X) (k : ℕ) :=
  0 < k ∧ Record h (n+k) (cell (n+k) x)

omit [MeasurableSpace X] in
/-- No intervening record.
Express a long wait by the absence of later records up to the cutoff. -/
theorem late_iff :
    Late h cell n k x ↔ ∀ j ≤ k, ¬ Hit h cell n x j := by
  constructor
  · rintro hl j hj ⟨hp,hr⟩
    exact hl (n+j) (by omega) (by omega) hr
  intro hh m hm hk hr
  apply hh (m-n) (by omega)
  exact ⟨by omega,by rwa [Nat.add_sub_of_le hm.le]⟩

/-- Existence almost everywhere.
Pass to the limit in the exponential upper bound. -/
theorem ae_hit (hc : 0 < c)
    (ht : ∀ k : ℕ, ν.real {x | x ∈ Q ∧ Late h cell n k x} ≤ C * exp (-(c*k))) :
    ∀ᵐ x ∂ν, x ∈ Q → ∃ k, Hit h cell n x k := by
  have hl := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  rw [ae_iff,← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  have hh := hl.const_mul C
  rw [mul_zero] at hh
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hh
  refine Eventually.of_forall fun k => (measureReal_mono ?_).trans (ht k)
  intro x hx
  change ¬ (x ∈ Q → ∃ j, Hit h cell n x j) at hx
  exact ⟨Classical.byContradiction fun hn => hx fun hq => (hn hq).elim,
    late_iff.mpr fun j _ hj => hx fun _ => ⟨j,hj⟩⟩

end Flows.Anosov.Records

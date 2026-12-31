module

public import Flows.Anosov.Records.RecordsWaiting

/-! # An exponential upper bound for long waits -/

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace Flows.Anosov.Records
variable {X : Type} {Q : Set X} {n k : ℕ} {x : X}
    {h : ℕ → X → ℝ} {cell : ℕ → X → Set X} {D : ℝ}

variable [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {ρ C c : ℝ}

/-- Negative exponential integral.
Bound a sublevel set by its exponentially weighted integral. -/
theorem lower_tail {f : X → ℝ} {b : ℝ} (hp : 0 ≤ ρ)
    (hi : Integrable (fun x => exp (-ρ * f x)) ν)
    (he : ∀ x ∈ Q, f x ≤ b) :
    ν.real Q ≤ exp (ρ*b) * ∫ x, exp (-ρ * f x) ∂ν := by
  have hs : Q ⊆ {x | exp (-(ρ*b)) ≤ exp (-ρ * f x)} := by
    intro x hx
    apply Real.exp_le_exp.mpr
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (he x hx) hp)
  have hh := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := ν) hs)
    (exp_pos _).le).trans (mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ => (exp_pos _).le) hi _)
  rw [exp_neg] at hh
  exact (inv_mul_le_iff₀ (exp_pos _)).mp hh

/-- Waiting set.
Use the record inequality at the last block. -/
theorem Record.tail (hr : Record h n Q)
    (hd : ∀ i ≤ n, ∀ x ∈ Q, ∀ y ∈ Q, h i x - h i y ≤ D)
    (hc : ∀ x ∈ Q, ∀ i, x ∈ cell i x) (hp : 0 ≤ ρ)
    (hi : Integrable (fun x => exp (-ρ * (h (n+k) x - h n x))) ν)
    (hb : (∫ x, exp (-ρ * (h (n+k) x - h n x)) ∂ν) ≤ C * exp (-(c*k))) :
    ν.real {x | x ∈ Q ∧ Late h cell n k x} ≤ exp (ρ*(2*D)) * C * exp (-(c*k)) := by
  rw [mul_assoc]
  refine (lower_tail (b := 2*D) hp hi ?_).trans
    (mul_le_mul_of_nonneg_left hb (exp_pos _).le)
  intro x hx
  exact sub_le_iff_le_add'.mpr (hr.wait hd hx.1 (hc x hx.1) hx.2)

end Flows.Anosov.Records

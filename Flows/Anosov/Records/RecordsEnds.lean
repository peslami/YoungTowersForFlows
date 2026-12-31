module

public import Flows.Anosov.Records.RecordsTerminalArc

/-! # Bounds at the two ends of a record -/

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace Flows.Anosov.Records
variable {X : Type} {Q : Set X} {n k : ℕ} {x : X}
    {h : ℕ → X → ℝ} {cell : ℕ → X → Set X} {D : ℝ}

variable {K i : ℕ} {f : ℕ → X → ℝ} {δ E b : ℝ}

/-- Height.
Add the linear drift to the sampled function. -/
def height (K : ℕ) (δ : ℝ) (f : ℕ → X → ℝ) (j : ℕ) (x : X) :=
  f (K*j) x + δ*(K*j : ℕ)

/-- One terminal bound.
Extend the estimate from block times to intermediate integers. -/
theorem record_end (hk : 0 < K) (hi : i ≤ K*n) (hx : x ∈ Q)
    (hr : Record (height K δ f) n Q)
    (hd : ∀ j ≤ K*n, ∀ x ∈ Q, ∀ y ∈ Q, f j x - f j y ≤ D)
    (hs : ∀ j ≤ i, i < j + K → f i x + δ*i - (f j x + δ*j) ≤ E) :
    f i x - f (K*n) x ≤ E + 2*D + δ*((K*n : ℕ) - (i:ℝ)) := by
  have h₁ : i/K ≤ n := (Nat.le_of_mul_le_mul_left
    ((Nat.mul_div_le i K).trans hi) hk)
  have h₂ : i < K*(i/K)+K := by
    have := Nat.mod_lt i hk
    have he := Nat.mod_add_div i K
    omega
  have h₃ := hr.earlier (fun j hj u hu v hv => by
    unfold height
    rw [add_sub_add_right_eq_sub]
    exact hd _ (Nat.mul_le_mul_left K hj) u hu v hv) hx _ h₁
  unfold height at h₃
  linarith only [h₃,hs _ (Nat.mul_div_le i K) h₂]

/-- Both ends.
Exponentiate the comparison with both endpoints. -/
theorem both_ends (hk : 0 < K) (hd' : 0 ≤ δ)
    (hr : Record (height K δ f) n Q)
    (hd : ∀ j ≤ K*n, ∀ x ∈ Q, ∀ y ∈ Q, f j x - f j y ≤ D)
    (hs : ∀ x ∈ Q, ∀ i ≤ K*n, ∀ j ≤ i, i < j + K →
      f i x + δ*i - (f j x + δ*j) ≤ E)
    (hz : ∃ z ∈ Q, ∀ i ≤ K*n, f i z ≤ b + δ*i) :
    let A := exp (max (D+b) (E+2*D))
    ∀ x ∈ Q, ∀ i ≤ K*n, exp (f i x) ≤ A*exp (2*δ*i) ∧
      exp (f i x)/exp (f (K*n) x) ≤ A*exp (2*δ*((K*n : ℕ)-(i:ℝ))) := by
  obtain ⟨z,hz,h⟩ := hz
  intro A x hx i hi
  unfold A
  rw [← exp_sub,← exp_add,← exp_add,exp_le_exp,exp_le_exp]
  constructor
  · linarith only [hd i hi x hx z hz,h i hi,le_max_left (D+b) (E+2*D),
      mul_nonneg hd' (Nat.cast_nonneg (α := ℝ) i)]
  have hh : (i:ℝ) ≤ (K*n : ℕ) := by exact_mod_cast hi
  linarith only [record_end hk hi hx hr hd (hs x hx i hi),
    le_max_right (D+b) (E+2*D),mul_nonneg hd' (sub_nonneg.mpr hh)]

end Flows.Anosov.Records

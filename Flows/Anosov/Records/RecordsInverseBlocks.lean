module

public import Flows.Anosov.Records.RecordsAtlasDecay
public import Flows.Anosov.Records.RecordsTerminalLabels

/-! # Inverse Jacobian estimates at block times -/

@[expose] public section
open Set Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Transverse Visits Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ : ℝ → M} {V : Volume M} {δ ρ : ℝ} {K n : ℕ}

/-- Height increments.
Rewrite the negative increment using the Jacobian identity. -/
theorem inverse_increment (v : Reference A V) (γ : ℝ → M)
    (K n j : ℕ) (δ ρ x : ℝ) :
    let h := height K δ (logJac v γ)
    exp (-ρ * (h (n+j) x - h n x)) =
      (exp (-δ*(K*j:ℕ)) * (v.jac (K*j:ℕ) (A.act (K*n:ℕ) (γ x)))⁻¹)^ρ := by
  dsimp only [height,logJac]
  rw [Nat.mul_add,add_comm (K*n),Nat.cast_add,v.jac_add,
    log_mul (v.jac_pos _ _).ne' (v.jac_pos _ _).ne',
    Real.rpow_def_of_pos (mul_pos (exp_pos _) (inv_pos.mpr (v.jac_pos _ _))),
    log_mul (exp_pos _).ne' (inv_ne_zero (v.jac_pos _ _).ne'),log_inv,log_exp]
  congr 1
  ring

variable [MeasurableSpace M] [BorelSpace M] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {ξ : Measure M} [IsFiniteMeasure ξ] {Q : Set ℝ} {k C c : ℝ}

/-- Inverse power.
Transfer the terminal integral bound to the cell. -/
theorem inverse_blocks (v : Reference A V)
    (hv : ∀ p, DifferentiableAt ℝ (fun t => log (v.jac t p)) 0)
    (hf : Continuous (divergence v)) (hp : ν Q ≠ 0) (hγ : AEMeasurable γ (ν.restrict Q))
    (hk : 0 < k) (hC : 0 ≤ C)
    (hT : ∀ E, MeasurableSet E →
      k*(arcMeasure ν Q γ).real (A.act (K*n:ℕ) ⁻¹' E) ≤ ξ.real E)
    (hi : ∀ t : ℝ, 0 ≤ t →
      (∫⁻ p, ENNReal.ofReal ((exp (-δ*t) * (v.jac t p)⁻¹)^ρ) ∂ξ) ≤
        ENNReal.ofReal (C * exp (-c*t))) (j : ℕ) :
    let h := height K δ (logJac v γ)
    let g := fun x => exp (-ρ * (h (n+j) x - h n x))
    let μ := (ν Q)⁻¹ • ν.restrict Q
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ (k⁻¹*C) * exp (-(c*K*j)) := by
  let t : ℝ := ↑(K*j:ℕ)
  let G := fun p => (exp (-δ*t) * (v.jac t p)⁻¹)^ρ
  have hm : Measurable G := by
    have hh : Continuous (fun p => v.jac t p) := by
      simp_rw [jac_exponential v hv hf]
      exact (total_continuous A hf t).rexp
    exact (measurable_const.mul hh.measurable.inv).pow_const _
  have hn (p) : 0 ≤ G p := Real.rpow_nonneg
    (mul_nonneg (exp_pos _).le (inv_nonneg.mpr (v.jac_pos _ _).le)) _
  have hu := terminal_real hp hγ hk (mul_nonneg hC (exp_pos _).le) hT hm hn
    (hi t (Nat.cast_nonneg _))
  have he : (fun x => exp (-ρ * (height K δ (logJac v γ) (n+j) x -
      height K δ (logJac v γ) n x))) = fun x => G (A.act (K*n:ℕ) (γ x)) :=
    funext (inverse_increment v γ K n j δ ρ)
  dsimp only
  rw [he]
  exact ⟨hu.1,hu.2.trans_eq (by unfold t; rw [Nat.cast_mul,← mul_assoc,
    neg_mul, mul_assoc c])⟩

end Flows.Anosov.Records

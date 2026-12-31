module

public import Flows.Anosov.Conformal.AppendixWeights
public import Flows.Anosov.Equilibrium.EquilibriumAction

/-! # The upper Gibbs bound and the entropy of the time-one map -/

@[expose] public section
open Set MeasureTheory Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    {A : Flow M} {μ : Measure M} {φ : M → ℝ} {P C α K : ℝ} {q : Partition M}

/-- Upper Gibbs bound.
At each positive word length, compare the mass of the cell containing
the point to the exponential of the orbit integral minus elapsed pressure. -/
def UpperGibbs (A : Flow M) (μ : Measure M) (φ : M → ℝ) (P C : ℝ)
    (q : Partition M) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ᵐ x ∂μ,
    Cells.mass μ (A.word q n) (A.word q n x) ≤ C * exp (A.logCost φ P n x)

variable [BorelSpace M]

/-- Integrated logarithmic cost.
Use invariance at every real time over the given interval. -/
theorem Invariant.logCost_integral (h : A.Invariant μ)
    (hφ : HolderControl φ α K) (ha : 0 < α) (P : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x, A.logCost φ P t x ∂μ) = t * ((∫ x, φ x ∂μ) - P) := by
  let _ : IsFiniteMeasure μ := ⟨h.1.trans_lt ENNReal.one_lt_top⟩
  let _ := A.compact
  have hc := hφ.continuous ha
  have he := Visits.mean_integral h.2 hc (B := K)
    (fun x => by simpa using hφ.bound x) ht
  unfold Visits.mean at he
  rw [integral_const_mul] at he
  replace he := congrArg (fun a => t * a) he
  simp only [mul_inv_cancel_left₀ ht.ne'] at he
  have hi : Integrable (Visits.total A φ t) μ := (Visits.total_continuous A hc t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  unfold logCost
  rw [integral_sub hi (integrable_const _),he,integral_const,smul_eq_mul,measureReal_def,
    h.1,ENNReal.toReal_one,one_mul,mul_sub]

/-- Entropy of the refined partition.
Discard the union of null cells before taking logarithms.
The additive loss is independent of the word length. -/
theorem UpperGibbs.refinement (hg : A.UpperGibbs μ φ P C q) (hc : 0 < C)
    (h : A.Invariant μ) (hφ : HolderControl φ α K) (ha : 0 < α)
    (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * (P - ∫ x, φ x ∂μ) ≤ A.refinedEntropy μ q n + log C := by
  let _ : IsFiniteMeasure μ := ⟨h.1.trans_lt ENNReal.one_lt_top⟩
  let _ := A.compact
  have hw := A.measurable_word q n
  have hi : Integrable (A.logCost φ P n) μ :=
    ((Visits.total_continuous A (hφ.continuous ha) n).sub continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, -A.logCost φ P n x - log C ∂μ) ≤
      ∫ x, -log (Cells.mass μ (A.word q n) (A.word q n x)) ∂μ := by
    refine integral_mono_ae (hi.neg.sub (integrable_const _))
      (Cells.finite μ hw (fun i => -log (Cells.mass μ (A.word q n) i))) ?_
    filter_upwards [Cells.positive hw,hg n hn] with x hx hb
    have hh := log_le_log hx hb
    rw [log_mul hc.ne' (exp_pos _).ne',log_exp] at hh
    linarith only [hh]
  rw [integral_sub (show Integrable (fun x => -A.logCost φ P n x) μ from hi.neg) (integrable_const _),integral_neg,
    h.logCost_integral hφ ha _ (by positivity),integral_const,smul_eq_mul,
    measureReal_def,h.1,ENNReal.toReal_one,one_mul] at he
  rw [word_entropy,Cells.formula hw]
  linarith only [he]

/-- Lower bound on the variational functional.
Subadditivity removes the additive loss from the entropy per step. -/
theorem UpperGibbs.le_energy (hg : A.UpperGibbs μ φ P C q) (hc : 0 < C)
    (h : A.Invariant μ) (hφ : HolderControl φ α K) (ha : 0 < α) :
    (P : EReal) ≤ A.energy φ μ := by
  let _ : IsFiniteMeasure μ := ⟨h.1.trans_lt ENNReal.one_lt_top⟩
  let a := P - ∫ x, φ x ∂μ
  have hb (n : ℕ) : 0 ≤ A.refinedEntropy μ q n := by
    rw [word_entropy]
    exact Cells.nonneg h.1 _
  have he (n : ℕ) : (n:ℝ) * a ≤ A.refinedEntropy μ q n + max (log C) 0 := by
    by_cases hn : 0 < n
    · exact (hg.refinement hc h hφ ha n hn).trans (add_le_add le_rfl (le_max_left _ _))
    rw [Nat.eq_zero_of_not_pos hn,Nat.cast_zero,zero_mul]
    exact add_nonneg (hb _) (le_max_right _ _)
  have hh : (a : EReal) ≤ A.entropy μ := by
    refine le_trans ?_ (le_iSup
      (fun p : Partition M => ⨅ n : ℕ, ((A.refinedEntropy μ p (n+1) / ((n:ℝ)+1) : ℝ) : EReal)) q)
    refine le_trans ?_ (Cells.rate (A.subadditive q h.1 (h.2 1)) hb he)
    refine le_iInf fun n => EReal.coe_le_coe ?_
    rw [Nat.cast_succ,le_div_iff₀ (by positivity),mul_comm]
  calc
    (P : EReal) = (a : EReal) + ((∫ x, φ x ∂μ : ℝ) : EReal) := by
      rw [← EReal.coe_add,show a + (∫ x, φ x ∂μ) = P from sub_add_cancel _ _]
    _ ≤ A.energy φ μ := add_le_add_left hh _

/-- Attainment of the variational pressure.
It suffices that the pressure used in the cell bound majorizes the
variational pressure. -/
theorem UpperGibbs.equilibrium (hg : A.UpperGibbs μ φ P C q) (hc : 0 < C)
    (h : A.Invariant μ) (hφ : HolderControl φ α K) (ha : α ∈ Ioc (0:ℝ) 1)
    (hp : A.pressure φ ≤ (P : EReal)) :
    A.Equilibrium φ μ := by
  refine ⟨⟨α,K,ha.1,ha.2,hφ⟩,h,fun ν hv => ?_⟩
  have hv' : A.energy φ ν ≤ A.pressure φ := le_iSup₂_of_le ν hv le_rfl
  exact hv'.trans (hp.trans (hg.le_energy hc h hφ ha.1))

end Flows.Anosov.Flow

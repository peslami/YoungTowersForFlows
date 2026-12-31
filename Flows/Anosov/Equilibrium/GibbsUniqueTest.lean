module

public import Flows.Anosov.Equilibrium.GibbsUniqueWords
public import Flows.Anosov.Conformal.AppendixInteger

/-! # Integrating a perturbed potential over an orbit ball -/

@[expose] public section
open Set Metric Filter Real MeasureTheory Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ ν : Measure M} {ε : ℝ}
variable [ChartedSpace Space M] {A : Flow M} {n : ℕ} {q b : Partition M} {r : ℝ}
variable {φ F : M → ℝ} {P α β K B ρ c C : ℝ}

/-- Lower Gibbs bound on orbit balls.
Choose a new constant for every positive radius and use that same
constant at all centers and all positive integer times. -/
def LowerGibbs (A : Flow M) (μ : Measure M) (φ : M → ℝ) (P : ℝ) :=
  ∀ r > 0, ∃ D > 0, ∀ n : ℕ, 0 < n → ∀ x,
    D * exp (A.logCost φ P n x) ≤ μ.real (A.orbitBall n r x)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Variation of the perturbation.
The integral over one unit of time is uniformly continuous. -/
theorem orbit_variation (A : Flow M) (hf : Continuous F) (ρ : ℝ) (he : 0 < ε) :
    ∃ d > 0, ∀ r ≤ d, ∀ n : ℕ, ∀ x, ∀ y ∈ A.orbitBall n r x,
      ρ * Visits.total A F n x - n*ε ≤ ρ * Visits.total A F n y := by
  let _ := A.compact
  have hc := (Visits.total_continuous A hf 1).const_mul ρ
  obtain ⟨d,hd,h⟩ := uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hc) ε he
  refine ⟨d,hd,?_⟩
  intro r hr n x y hy
  have hi : ∀ k ∈ Finset.range n,
      ρ * Visits.total A F 1 (A.act k x) - ε ≤ ρ * Visits.total A F 1 (A.act k y) := by
    intro k hk
    have hu := h ((hy k (Finset.mem_range.mp hk)).trans_le hr)
    rw [Real.dist_eq,abs_lt] at hu
    linarith only [hu.2]
  have hg := Finset.sum_le_sum hi
  rwa [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,A.integer_integral hf,A.integer_integral hf] at hg

/-- Comparison on each orbit ball.
Keep the orbit integral in the lower bound at the center. -/
theorem LowerGibbs.perturb [IsFiniteMeasure μ] (h : A.LowerGibbs μ φ P)
    (hf : Continuous F) (ρ : ℝ) (he : 0 < ε) :
    ∃ d > 0, ∀ r ∈ Ioc (0:ℝ) d, ∃ D : ℝ, ∀ n : ℕ, 0 < n → ∀ x,
      exp (A.logCost φ P n x + ρ * Visits.total A F n x - n*ε + D) ≤
        ∫ y in A.orbitBall n r x, exp (ρ * Visits.total A F n y) ∂μ := by
  let _ := A.compact
  obtain ⟨d,hd,hv⟩ := A.orbit_variation hf ρ he
  refine ⟨d,hd,?_⟩
  intro r hr
  obtain ⟨D,hD,hg⟩ := h r hr.1
  refine ⟨log D,?_⟩
  intro n hn x
  have hi : Integrable (fun y => exp (ρ * Visits.total A F n y)) μ :=
    (Real.continuous_exp.comp ((Visits.total_continuous A hf n).const_mul ρ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let a := ρ * Visits.total A F n x - n*ε
  have hu := setIntegral_mono_on (integrable_const (μ := μ) (exp a)).integrableOn
    hi.integrableOn (A.open_orbitBall n r x).measurableSet
    (fun y hy => exp_le_exp.mpr (hv r hr.2 n x y hy))
  rw [setIntegral_const,smul_eq_mul] at hu
  refine le_trans ?_ hu
  rw [show A.logCost φ P n x + ρ * Visits.total A F n x - n*ε + log D =
    log D + A.logCost φ P n x + a by unfold a; ring,exp_add,exp_add,exp_log hD]
  exact mul_le_mul_of_nonneg_right (hg n hn x) (exp_pos _).le

/-- Entropy cost of the additional itinerary.
Use invariance and subadditivity at every positive word length. -/
theorem Invariant.word_cost [IsFiniteMeasure ν] (h : A.Invariant ν)
    (hb : Cells.H ν b.code ≤ ε) (n : ℕ) (hn : 0 < n) :
    A.refinedEntropy ν b n ≤ (n:ℝ)*ε := by
  have h₁ : A.refinedEntropy ν b 1 ≤ ε := by
    rw [word_entropy]
    refine (Cells.mono (A.measurable_word b 1) b.measurable ?_).trans hb
    intro x y he
    funext i
    have hi : i.val = 0 := by omega
    simpa [word,hi] using he
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h' : n = 0
    · simpa [h'] using h₁
    refine (A.subadditive b h.1 (h.2 1) n 1).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (Nat.pos_of_ne_zero h')) h₁

end Flows.Anosov.Flow

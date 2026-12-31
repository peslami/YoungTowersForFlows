module

public import Flows.Anosov.Visits.VisitsInvariant

/-! # Contraction of an exponential integral -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]

/-- Exponential integral.
Integrate the exponential of the scaled orbit integral. -/
def moment (A : Flow M) (μ : Measure M) (F : M → ℝ) (ρ t : ℝ) :=
  ∫ x, exp (ρ * total A F t x) ∂μ

/-- Limit at a fixed amplitude.
Use dominated convergence along the sequence of elapsed times. -/
theorem borel_limit (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hF : Measurable F) (hb : ∀ x, |F x| ≤ B) :
    ∃ u : ℕ → ℝ, (∀ n, 0 < u n) ∧ Tendsto u atTop atTop ∧
      ∀ K : ℝ, 0 < K → Tendsto (fun n => moment A μ F (K/u n) (u n)) atTop
        (𝓝 (exp (K * ∫ x, F x ∂μ))) := by
  obtain ⟨u,hp,hu,hg⟩ := borel_sequence ht he hμ hF hb
  refine ⟨u,hp,hu,fun K hK => ?_⟩
  have hm (n) : Measurable (fun x => exp (K * mean A F (u n) x)) :=
    (measurable_const.mul (borel_mean hF A (hp n).le)).exp
  have hs (n) : ∀ᵐ x ∂μ, ‖exp (K * mean A F (u n) x)‖ ≤ exp (K * B) := by
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_abs_le (mean_bound A hb (hp n) x)) hK.le)
  have h := tendsto_integral_of_dominated_convergence (fun _ => exp (K*B))
    (fun n => (hm n).aestronglyMeasurable) (integrable_const _) hs
    (f := fun _ => exp (K * ∫ x, F x ∂μ)) (hg.mono fun _ hx => (hx.const_mul K).rexp)
  rw [integral_const,Measure.real,hμ,ENNReal.toReal_one,one_smul] at h
  simpa only [mean,moment,div_eq_mul_inv,mul_assoc] using h

/-- Limit for continuous observables.
Apply the Borel estimate to continuous functions. -/
theorem scale_limit (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hF : Continuous F) (hb : ∀ x, |F x| ≤ B) :
    ∃ u : ℕ → ℝ, (∀ n, 0 < u n) ∧ Tendsto u atTop atTop ∧
      ∀ K : ℝ, 0 < K → Tendsto (fun n => moment A μ F (K/u n) (u n)) atTop
        (𝓝 (exp (K * ∫ x, F x ∂μ))) :=
  borel_limit ht he hμ hF.measurable hb

/-- Amplitude for negative mean.
Absorb a prescribed positive factor into exponential decay. -/
theorem amplitude {b C : ℝ} (hb : b < 0) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ C * exp (K*b) < 1 := by
  let K := (|log C|+1) / -b
  have hp : 0 < K := div_pos (by positivity) (neg_pos.mpr hb)
  have he : K*b = -(|log C|+1) := by
    unfold K
    rw [div_neg,neg_mul,div_mul_cancel₀ _ hb.ne]
  refine ⟨K,hp,?_⟩
  rw [← exp_log hC,← exp_add,exp_lt_one_iff,he]
  linarith only [le_abs_self (log C)]

/-- One contracting time interval.
Choose the exponent after fixing the constant in the product estimate. -/
theorem contracting (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hF : Continuous F) (hb : ∀ x, |F x| ≤ B)
    (hm : (∫ x, F x ∂μ) < 0) {C : ℝ} (hC : 0 < C) :
    ∃ ρ u : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 0 < u ∧ C * moment A μ F ρ u < 1 := by
  obtain ⟨K,hK,hk⟩ := amplitude hm hC
  obtain ⟨u,hp,hu,h⟩ := scale_limit ht he hμ hF hb
  obtain ⟨n,h₁,h₂⟩ := (((h K hK).const_mul C).eventually (gt_mem_nhds hk) |>.and
    (hu.eventually (eventually_ge_atTop K))).exists
  exact ⟨K / u n,u n,div_pos hK (hp n),(div_le_one (hp n)).mpr h₂,hp n,h₁⟩

end Flows.Anosov.Visits

module

public import Flows.Anosov.Visits.VisitsDeficitMoment

/-! # Exponential tails for both visit functions -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology NNReal
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F χ : M → ℝ} {K : ℝ≥0} {φ : ℝ → ℝ} {B H η a τ C : ℝ}

/-- Integer time estimate.
Pass from real integrals to nonnegative integrals at integer times. -/
theorem integer_estimate {ρ d : ℝ} (hF : Measurable F) (hb : ∀ p, |F p| ≤ B)
    (hd : ∀ t, 0 ≤ t → moment A μ F ρ t ≤ C * exp (-d*t)) (n : ℕ) :
    (∫⁻ p, ENNReal.ofReal (future A F ρ n p) ∂μ) ≤ ENNReal.ofReal (C * exp (-d*n)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (show Integrable (future A F ρ n) μ from borel_exp A hF hb ρ (Nat.cast_nonneg n))
    (ae_of_all _ fun _ => (exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (hd n (Nat.cast_nonneg n))

/-- Fractional power estimate.
Apply exponential decay for an observable of negative mean. -/
theorem global_power (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hw : ∀ p, Nonempty (ProductChart A μ p))
    (hη : 0 < η) (hF : Framework.HolderControl F η B) (hm : (∫ p, F p ∂μ) < 0) :
    ∃ τ C : ℝ, 0 < τ ∧ 0 ≤ C ∧ (∫⁻ p, (improper A F p)^τ ∂μ) ≤ ENNReal.ofReal C := by
  obtain ⟨ε,hε,hd⟩ := exponential ht he hμ hw hη hF hm
  have hr := lt_min hε zero_lt_one
  obtain ⟨C,d,hC,hc,hh⟩ := hd (min ε 1) ⟨hr,min_le_left _ _⟩
  have h := hF.continuous hη
  have h' := integer_estimate (A := A) (μ := μ) h.measurable (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) hh
  refine ⟨min ε 1,_,hr,?_,improper_integral A h (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) hF.nonneg
    ⟨hr,min_le_right _ _⟩ hc hC.le h'⟩
  exact mul_nonneg (exp_pos _).le (tsum_nonneg fun _ => mul_nonneg hC.le (exp_pos _).le)

/-- Global tail estimate.
Include integrability of the weight and almost everywhere finiteness of the deficit. -/
def GlobalTail (A : Flow M) (μ : Measure M) (χ : M → ℝ) (a : ℝ) :=
  ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
    (∫⁻ p, weight A χ a ρ p ∂μ) ≤ ENNReal.ofReal C ∧
    (∀ᵐ p ∂μ, deficit A χ a p ≠ ∞) ∧
    ∀ R : ℝ, 0 ≤ R → μ {p | ENNReal.ofReal R < deficit A χ a p} ≤
      ENNReal.ofReal (C * exp (-ρ*R))

/-- Tail estimate from exponential decay.
Use a summable majorant at the integer times. -/
theorem Visit.global_tail (h : Visit χ) (ha : 0 < a)
    {ρ d : ℝ} (hr : 0 < ρ) (hC : 0 < C) (hd : 0 < d)
    (he : ∀ t, 0 ≤ t → moment A μ (fun p => 2*a - χ p) ρ t ≤ C * exp (-d*t)) :
    GlobalTail A μ χ a := by
  have hb (p : M) : |2*a - χ p| ≤ |2*a| + 1 := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (h.bounds p).1]
    exact add_le_add le_rfl (h.bounds p).2
  have hi := h.weight_integral A ha.le hr hC.le hd
    (integer_estimate (measurable_const.sub h.measurable) hb he)
  let D := exp (ρ*a) * (∑' n : ℕ, C * exp (-d*n))
  have hD : 0 < max 1 D := zero_lt_one.trans_le (le_max_left _ _)
  have hw := hi.trans (ENNReal.ofReal_le_ofReal (le_max_right 1 D))
  obtain ⟨hf,ht⟩ := h.tail A hr hD.le hw
  exact ⟨ρ,_,hr,hD,hw,hf,fun R _ => ht R⟩

/-- For Lemma 12.4. Tail estimate for ordinary visits.
Apply exponential decay directly to the shifted Hölder observable. -/
theorem Visit.ordinary_tail (hχ : Visit χ)
    (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hw : ∀ p, Nonempty (ProductChart A μ p))
    (hη : 0 < η) (hh : Framework.HolderControl χ η H)
    (ha : 0 < a) (hm : a < (∫ p, χ p ∂μ)/3) : GlobalTail A μ χ a := by
  have hg : Framework.HolderControl (fun p => 2*a - χ p) η (H+|-(2*a)|) := by
    convert signed_holder hh (-(2*a)) false using 1
    funext p
    simp only [signed,Bool.false_eq_true,ite_false]
    ring
  obtain ⟨ε,hε,hd⟩ := exponential ht he hμ hw hη hg (hχ.rate hμ ha hm).2
  obtain ⟨C,d,hC,hc,h⟩ := hd ε ⟨hε,le_rfl⟩
  exact hχ.global_tail ha hε hC hc h

/-- Tail estimate for cutoff visits.
Apply the doubled estimate with the integral bound at a fractional power. -/
theorem Cutoff.global_tail (h : Cutoff K φ) (hχ : Visit χ)
    (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hw : ∀ p, Nonempty (ProductChart A μ p))
    (hη : 0 < η) (hh : Framework.HolderControl χ η H) (hF : Framework.HolderControl F η B)
    (hn : (∫ p, F p ∂μ) < 0) (ha : 0 < a)
    (hm : a < (∫ p, visits A F χ φ p ∂μ)/3) : GlobalTail A μ (visits A F χ φ) a := by
  obtain ⟨τ,C,hτ,hC,hi⟩ := global_power ht he hμ hw hη hF hn
  obtain ⟨ρ,D,c,hr,hD,hc,h'⟩ := h.rate hχ ht he hμ hw hη hh hF hτ hC hi ha hm
  exact (h.visit hχ A (hF.continuous hη)).global_tail ha hr hD hc h'

end Flows.Anosov.Visits

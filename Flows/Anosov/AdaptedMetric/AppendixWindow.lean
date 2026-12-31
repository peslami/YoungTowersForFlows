module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Contraction of symmetric time integrals -/

@[expose] public section
open Real MeasureTheory intervalIntegral Set
noncomputable section
namespace Flows.Anosov.Equilibrium
variable {f : ℝ → ℝ} {T C : ℝ}

/-- The symmetric time integral of the energy. -/
def window (f : ℝ → ℝ) (T t : ℝ) := ∫ s in t-T..t+T, f s

/-- Only the endpoint energies appear in the derivative. -/
theorem window_deriv (hf : Continuous f) (T t : ℝ) :
    HasDerivAt (window f T) (f (t+T) - f (t-T)) t := by
  let F := fun x => ∫ s in (0:ℝ)..x, f s
  have hd (x : ℝ) : HasDerivAt F (f x) x :=
    integral_hasDerivAt_right (hf.intervalIntegrable _ _) hf.stronglyMeasurable.stronglyMeasurableAtFilter
      hf.continuousAt
  have hh : window f T = fun x => F (x+T) - F (x-T) := by
    funext x
    unfold window F
    rw [integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have h := ((hd (t+T)).comp t ((hasDerivAt_id' t).add_const T)).sub
    ((hd (t-T)).comp t ((hasDerivAt_id' t).sub_const T))
  rw [hh]
  simp only [Function.comp_def,mul_one] at h
  exact h

/-- An upper bound relative to the left endpoint
gives an upper bound on the full integral. -/
theorem window_bound (hf : Continuous f) (hT : 0 < T)
    (h : ∀ x y, x ≤ y → f y ≤ C * f x) (t : ℝ) :
    window f T t ≤ (2*T*C) * f (t-T) := by
  have hle : t-T ≤ t+T := by linarith
  refine (integral_mono_on hle (hf.intervalIntegrable _ _)
    (intervalIntegrable_const (c := C * f (t-T))) (fun y hy => h _ _ hy.1)).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

/-- The exponential rate is uniform for the fixed
half-length and upper bound. -/
def rate (T C : ℝ) := (4*T*C)⁻¹

/-- Halving energy between the two endpoints makes
the exponentially weighted moving integral nonincreasing. -/
theorem weighted_window (hf : Continuous f) (hT : 0 < T) (hC : 0 < C)
    (h : ∀ x y, x ≤ y → f y ≤ C * f x)
    (he : ∀ t, f (t+T) ≤ f (t-T) / 2) :
    Antitone (fun t => exp (rate T C * t) * window f T t) := by
  have hd (t : ℝ) := (((hasDerivAt_id' t).const_mul (rate T C)).exp).mul (window_deriv hf T t)
  refine antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt) (fun t => ?_)
  refine (hd t).deriv.trans_le ?_
  have hu : rate T C * window f T t ≤ f (t-T) / 2 := by
    unfold rate
    rw [inv_mul_le_iff₀ (by positivity : 0 < 4*T*C)]
    exact (window_bound hf hT h t).trans_eq (by ring)
  have hs := mul_nonpos_of_nonneg_of_nonpos (exp_pos (rate T C * t)).le
    (show rate T C * window f T t + (f (t+T)-f (t-T)) ≤ 0 by linarith [he t])
  linarith only [hs]

/-- The symmetric integral has an exponential
contraction estimate with leading constant one at every real time. -/
theorem window_decay (hf : Continuous f) (hT : 0 < T) (hC : 0 < C)
    (h : ∀ x y, x ≤ y → f y ≤ C * f x)
    (he : ∀ t, f (t+T) ≤ f (t-T) / 2) {t : ℝ} (ht : 0 ≤ t) :
    window f T t ≤ exp (-(rate T C * t)) * window f T 0 := by
  rw [exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  simpa using weighted_window hf hT hC h he ht

/-- Choose the same integration window and the same
positive decay exponent for all energies with given hyperbolicity bounds. -/
theorem common_window {c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ T a : ℝ, 0 < T ∧ 0 < a ∧ ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      (∀ x y, x ≤ y → f y ≤ C * exp (-(c*(y-x))) * f x) →
      ∀ t : ℝ, 0 ≤ t → window f T t ≤ exp (-(a*t)) * window f T 0 := by
  let T := (|log (2*C)| + 1) / c
  have hT : 0 < T := by unfold T; positivity
  refine ⟨T,rate T C,hT,by unfold rate; positivity,?_⟩
  intro g hg hn h t ht
  refine window_decay hg hT hC ?_ ?_ ht
  · intro x y hxy
    have hle := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le (sub_nonneg.mpr hxy)))
    exact (h x y hxy).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hC.le hle) (hn _))
  · intro x
    have haux : c*T = |log (2*C)| + 1 := mul_div_cancel₀ _ hc.ne'
    have hle : 2*C ≤ exp (c*(x+T-(x-T))) := by
      rw [← log_le_iff_le_exp (by positivity)]
      linarith [le_abs_self (log (2*C)),abs_nonneg (log (2*C))]
    refine (h (x-T) (x+T) (by linarith)).trans ?_
    rw [exp_neg,← div_eq_mul_inv]
    have hb : C / exp (c*(x+T-(x-T))) ≤ 1/2 :=
      (div_le_iff₀ (exp_pos _)).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_right hb (hn (x-T))]

end Flows.Anosov.Equilibrium
end

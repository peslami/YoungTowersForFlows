module

public import Flows.Anosov.Visits.VisitsBlock

/-! # Iteration over blocks of elapsed time -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {ρ u C : ℝ}

/-- Decay rate.
Dominate a strict contraction by an exponential. -/
theorem rate {a : ℝ} (ha : a < 1) (u : ℝ) : ∃ c : ℝ, 0 < c ∧ a ≤ exp (-c*u) := by
  have hc : Continuous (fun c : ℝ => exp (-c*u)) := by fun_prop
  have he : ∀ᶠ c : ℝ in 𝓝[>] 0, a < exp (-c*u) :=
    (hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually_const_lt (by simpa using ha)
  obtain ⟨c,hc',h⟩ := (Eventually.and (show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin) he).exists
  exact ⟨c,hc',h.le⟩

/-- Iteration with a remainder.
Separate the last incomplete time interval. -/
theorem iterate_factor {I : ℝ → ℝ} (hu : 0 < u)
    (hh : ∀ t, 0 ≤ t → 0 ≤ I t) (hb : ∀ t, 0 ≤ t → t ≤ u → I t ≤ exp B)
    (hm : ∀ s, 0 ≤ s → I (u+s) ≤ C * I s) (h : C < 1) :
    ∃ D c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → I t ≤ exp (D-c*t) := by
  obtain ⟨c,hc',ha⟩ := rate h u
  let D := B + c*u
  have hi (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (hn : t ≤ n*u) : I t ≤ exp (D-c*t) := by
    induction n generalizing t with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at hn
      exact (hb t ht (hn.trans hu.le)).trans (exp_le_exp.mpr
        (by unfold D; linarith only [mul_le_mul_of_nonneg_left (hn.trans hu.le) hc'.le]))
    | succ n ih =>
      by_cases h₀ : t ≤ u
      · exact (hb t ht h₀).trans (exp_le_exp.mpr
          (by unfold D; linarith only [mul_le_mul_of_nonneg_left h₀ hc'.le]))
      have h₁ := sub_nonneg.mpr (le_of_not_ge h₀)
      have h₂ := hm (t-u) h₁
      rw [add_sub_cancel] at h₂
      apply h₂.trans
      rw [show D-c*t = -c*u + (D-c*(t-u)) by ring,exp_add]
      apply mul_le_mul ha (ih (t-u) h₁ ?_) (hh _ h₁) (exp_pos _).le
      rw [Nat.cast_succ,add_mul,one_mul] at hn
      linarith only [hn]
  refine ⟨D,c,hc',fun t ht => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (t/u)
  exact hi n t ht ((div_lt_iff₀ hu).mp hn).le

/-- Iteration of the product bound.
Absorb the fixed product constant into the contraction. -/
theorem iterate {I : ℝ → ℝ} (hu : 0 < u)
    (hh : ∀ t, 0 ≤ t → 0 ≤ I t) (hb : ∀ t, 0 ≤ t → t ≤ u → I t ≤ exp B)
    (hm : ∀ s, 0 ≤ s → I (u+s) ≤ C * I u * I s) (h : C * I u < 1) :
    ∃ D c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → I t ≤ exp (D-c*t) :=
  iterate_factor hu hh hb hm h

/-- Integrability for continuous functions.
Use compactness at fixed elapsed time. -/
theorem moment_integrable (A : Flow M) (hF : Continuous F) (ρ t : ℝ) :
    Integrable (fun x => exp (ρ * total A F t x)) μ := by
  have : CompactSpace M := A.compact
  exact (continuous_const.mul (total_continuous A hF t)).rexp.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Integrability for Borel functions.
Apply the uniform orbit bound. -/
theorem borel_exp (A : Flow M) (hF : Measurable F) (hb : ∀ x, |F x| ≤ B)
    (ρ : ℝ) {t : ℝ} (ht : 0 ≤ t) : Integrable (fun x => exp (ρ * total A F t x)) μ := by
  apply (integrable_const (exp (|ρ| * (B * |t|)))).mono'
    (measurable_const.mul (borel_total hF A ht)).exp.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (exp_pos _).le]
  apply exp_le_exp.mpr
  apply (le_abs_self _).trans
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_left (total_bound A hb _ _) (abs_nonneg _)

/-- Bound for short Borel integrals.
Control the remainder using the maximum time. -/
theorem borel_small (A : Flow M) (hμ : μ univ = 1) (hF : Measurable F)
    (hb : ∀ x, |F x| ≤ B) (hb' : 0 ≤ B) (hr : 0 < ρ) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ u) :
    moment A μ F ρ t ≤ exp (ρ*(B*u)) := by
  have h := integral_mono (borel_exp (μ := μ) A hF hb ρ ht) (integrable_const
    (exp (ρ*(B*u)))) (fun x => exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_of_abs_le (total_bound A hb t x)).trans
        (mul_le_mul_of_nonneg_left ((abs_of_nonneg ht).trans_le hu) hb')) hr.le))
  rwa [integral_const,Measure.real,hμ,ENNReal.toReal_one,one_smul] at h

/-- Bound for short continuous integrals.
Apply the Borel bound to continuous functions. -/
theorem moment_small (A : Flow M) (hμ : μ univ = 1) (hF : Continuous F)
    (hb : ∀ x, |F x| ≤ B) (hb' : 0 ≤ B) (hr : 0 < ρ) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ u) :
    moment A μ F ρ t ≤ exp (ρ*(B*u)) :=
  borel_small A hμ hF.measurable hb hb' hr ht hu

/-- Product estimate.
Use one factor for all nonnegative time intervals and exponents up to one. -/
def ProductBound (A : Flow M) (μ : Measure M) (F : M → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ ρ, 0 < ρ → ρ ≤ 1 → ∀ t, 0 ≤ t → ∀ u, 0 ≤ u →
    moment A μ F ρ (t+u) ≤ C * moment A μ F ρ t * moment A μ F ρ u

/-- Decay for one exponent.
Iterate one contracting interval and control the remainder. -/
theorem one_exponent (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hF : Continuous F) (hb : ∀ x, |F x| ≤ B)
    (hb' : 0 ≤ B) (hm : (∫ x, F x ∂μ) < 0) (h : ProductBound A μ F) :
    ∃ ρ D c : ℝ, 0 < ρ ∧ 0 < c ∧ ∀ t, 0 ≤ t → moment A μ F ρ t ≤ exp (D-c*t) := by
  obtain ⟨K,hK,hk⟩ := h
  obtain ⟨r,s,hr,hr',hs,hs'⟩ := contracting ht he hμ hF hb hm hK
  obtain ⟨D,c,hc,h⟩ := iterate hs (I := moment A μ F r)
    (fun _ _ => integral_nonneg fun _ => (exp_pos _).le)
    (fun _ ht' hu => moment_small A hμ hF hb hb' hr ht' hu) (hk r hr hr' s hs.le) hs'
  exact ⟨r,D,c,hr,hc,h⟩

end Flows.Anosov.Visits

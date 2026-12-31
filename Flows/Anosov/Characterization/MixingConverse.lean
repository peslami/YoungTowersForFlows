module

public import Flows.Anosov.Equilibrium.Variational
public import Flows.Anosov.Plante.PassageTimes

/-! # Open sets and the converse implication in Theorem B -/

@[expose] public section
open Set MeasureTheory Filter Topology Real Flows.Framework
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M}

/-- For Theorem B. A test in an open set. The cone over a ball has
positive integral for every finite measure of full support. -/
theorem open_test [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (f : M → ℝ) (K : ℝ), HolderControl f 1 K ∧
      Function.support f ⊆ U ∧ 0 < ∫ x, f x ∂μ := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hU x hx
  let f := fun y => max (r - dist y x) 0
  have hf : 0 ≤ f := fun _ => le_max_right _ _
  have hu : HolderControl f 1 (r+1) := by
    refine ⟨by positivity,fun y => ?_,fun y z => ?_⟩
    · rw [Real.norm_eq_abs,abs_of_nonneg (hf y)]
      exact (max_le (sub_le_self _ dist_nonneg) hr.le).trans (by linarith)
    rw [Real.norm_eq_abs,rpow_one]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact (abs_dist_sub_le _ _ _).trans
      (le_mul_of_one_le_left dist_nonneg (by linarith))
  refine ⟨f,r+1,hu,?_,?_⟩
  · intro y hy
    apply hb
    by_contra ht
    exact hy (max_eq_right (sub_nonpos.mpr (le_of_not_gt ht)))
  exact integral_pos_of_integrable_nonneg_ne_zero (hu.continuous zero_lt_one)
    (hu.integrable zero_lt_one) hf (x := x) (by simp [f,hr.le,hr.ne'])

variable [ChartedSpace Space M] {A : Flow M}

/-- For Theorem B. Eventual passage. Only the estimate at the two
Lipschitz exponents is needed. -/
theorem top_of_rate [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {C c : ℝ} (hc : 0 < c) (h : CorrelationRate A.borelFlow μ ℝ 1 1 C c) :
    A.TopMixing := by
  intro U V hU hu hV hv
  obtain ⟨f,K,hf,h₁,hi⟩ := open_test (μ := μ) hU hu
  obtain ⟨g,L,hg,h₂,hj⟩ := open_test (μ := μ) hV hv
  have he : Tendsto (fun t : ℝ => exp (-c*t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  have hz : Tendsto (fun t => C * exp (-c*t) * K * L) atTop (𝓝 0) := by
    simpa using (((he.const_mul C).mul_const K).mul_const L)
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 0,hz.eventually_lt_const (mul_pos hi hj)] with t ht hb
  by_contra! hn
  have e : (fun x => f x * g (A.borelFlow.act t x)) = (fun _ => (0:ℝ)) := by
    funext x
    by_cases hx : f x = 0
    · simp [hx]
    exact mul_eq_zero.mpr (.inr (by_contra fun hy => hn x (h₁ hx) (h₂ hy)))
  have hl := (h f g K L hf hg t ht).trans_lt hb
  rw [correlation,e,integral_zero,zero_sub,norm_neg,Real.norm_of_nonneg
    (mul_pos hi hj).le] at hl
  exact lt_irrefl _ hl

/-- For Theorem B. One equilibrium measure suffices. The existence
and full support of the chosen equilibrium measure enter explicitly. -/
theorem top_of_equilibrium {φ : M → ℝ} [Measure.IsOpenPosMeasure μ]
    (he : A.Equilibrium φ μ) (hm : A.ExponentialMixing μ ℝ) : A.TopMixing := by
  let _ : IsFiniteMeasure μ := ⟨he.2.1.1.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨_,_,_,hc,hr⟩ := hm 1 1 one_pos le_rfl one_pos le_rfl
  exact top_of_rate hc hr

end Flows.Anosov.Flow

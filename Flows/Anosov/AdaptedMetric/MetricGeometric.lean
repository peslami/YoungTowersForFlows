module

public import Flows.Anosov.AdaptedMetric.MetricVariational
public import Flows.Anosov.Equilibrium.EquilibriumGeometricFactor
public import Flows.Anosov.Equilibrium.GibbsEntropy

/-! # The geometric potential under change of metric -/

@[expose] public section
open Manifold Bundle MeasureTheory Real Flows.Framework
noncomputable section
namespace Flows.Anosov.Flow.AdaptedMetric
open Normal Equilibrium
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} (G : A.AdaptedMetric)

/-- Geometric potential in the adapted metric. -/
def geometric : M → ℝ := @potential M G.space _ G.model

/-- Comparison of unstable expansion.
Compare the two lengths at the initial and terminal points of the same orbit. -/
theorem factors :
    ∃ K : ℝ, 0 < K ∧ ∀ t x,
      A.un t x ≤ K * @Flow.un M G.space _ G.model t x ∧
      @Flow.un M G.space _ G.model t x ≤ K * A.un t x := by
  let := A.smooth
  let := A.compact
  let := A.metric
  obtain ⟨g,hg,he⟩ := A.regular.exists_contMDiff
  have hm : IsContinuousRiemannianBundle Space (fun x : M => TangentSpace I₃ x) :=
    ⟨g,hg.continuous,he⟩
  obtain ⟨C,hC,h⟩ := lengthIn_le G.g A.metric G.continuous hm
  obtain ⟨D,hD,k⟩ := lengthIn_le A.metric G.g hm G.continuous
  have hc := zero_lt_one.trans_le hC
  have hd := zero_lt_one.trans_le hD
  refine ⟨C*D,by positivity,fun t x => ?_⟩
  obtain ⟨_,v,_,hx,_,hv⟩ := A.unstable_line x
  obtain ⟨hn,hl⟩ := hv x hx
  have hu : v x ∈ A.unstable x := by rw [hl]; exact Submodule.mem_span_singleton_self _
  let y := A.act t x
  let w := A.push t x (v x)
  let b := @Flow.un M G.space _ G.model t x
  have hb : 0 < b := @Flow.factor_pos M G.space _ G.model _ A.unstable_line t x
  have ha : 0 < A.un t x := A.factor_pos A.unstable_line t x
  have h₁ : lengthIn A.metric y w = A.un t x * lengthIn A.metric x (v x) :=
    A.factor_spec A.unstable_line t x _ hu
  have h₂ : lengthIn G.g y w = b * lengthIn G.g x (v x) :=
    @Flow.factor_spec M G.space _ G.model _ A.unstable_line t x _ hu
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < lengthIn A.metric x (v x) from A.len_pos x hn)
    rw [← h₁]
    refine (k y w).trans ?_
    rw [h₂]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h x (v x)) hb.le) hd.le).trans_eq
      (by unfold b; ring)
  · have hp : 0 < lengthIn G.g x (v x) := @Flow.len_pos M G.space _ G.model x _ hn
    apply le_of_mul_le_mul_right _ hp
    change b * _ ≤ _
    rw [← h₂]
    refine (h y w).trans ?_
    rw [h₁]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (k x (v x)) ha.le) hc.le).trans_eq
      (by ring)

/-- Uniform error in geometric orbit integrals.
The bound is independent of the duration and the base point. -/
theorem cost_bound :
    ∃ C : ℝ, ∀ t x, |A.logCost G.geometric 0 t x - A.logCost (potential A) 0 t x| ≤ C := by
  obtain ⟨K,hK,h⟩ := G.factors
  refine ⟨log K,fun t x => ?_⟩
  have he : exp (A.logCost G.geometric 0 t x) = (@Flow.un M G.space _ G.model t x)⁻¹ :=
    @geometric_factor M G.space _ G.model x t
  have hb : 0 < @Flow.un M G.space _ G.model t x :=
    @Flow.factor_pos M G.space _ G.model _ A.unstable_line t x
  have ha : 0 < A.un t x := A.factor_pos A.unstable_line t x
  rw [abs_le]
  constructor
  · rw [neg_le,neg_sub,← exp_le_exp,exp_sub,he,geometric_factor,exp_log hK,
      inv_div_inv,div_le_iff₀ ha]
    exact (h t x).2
  rw [← exp_le_exp,exp_sub,he,geometric_factor,exp_log hK,inv_div_inv,div_le_iff₀ hb]
  exact (h t x).1

/-- Regularity in the original metric. -/
theorem geometric_holder :
    ∃ α K : ℝ, (0 < α ∧ α ≤ 1) ∧ HolderControl G.geometric α K := by
  obtain ⟨D,hD,h⟩ := G.comparable_dist
  obtain ⟨α,K,ha,hf⟩ := @potential_holder M G.space _ G.model
  exact ⟨α,_,ha,change_bound G.space _ hD (fun x y => (h x y).1) ha.1 hf⟩

variable [MeasurableSpace M] [BorelSpace M]

/-- Equality of geometric integrals.
Integrating the uniform error gives a bound on every positive multiple of
the difference of the two integrals. -/
theorem integral_eq {μ : Measure M} (hμ : A.Invariant μ) :
    (∫ x, G.geometric x ∂μ) = ∫ x, potential A x ∂μ := by
  let := A.compact
  let : IsFiniteMeasure μ := ⟨hμ.1.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨C,hC⟩ := G.cost_bound
  obtain ⟨α,K,ha,hf⟩ := G.geometric_holder
  obtain ⟨β,L,hb,hg⟩ := potential_holder A
  by_contra hn
  have hd := abs_pos.mpr (sub_ne_zero.mpr hn)
  let t := (|C|+1) / |(∫ x, G.geometric x ∂μ) - ∫ x, potential A x ∂μ|
  have ht : 0 < t := div_pos (by positivity) hd
  have hi (f : M → ℝ) (h : Continuous f) : Integrable (A.logCost f 0 t) μ :=
    (A.logCost_continuous h continuous_id (continuous_const (y := t)) 0).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h : ‖∫ x, A.logCost G.geometric 0 t x - A.logCost (potential A) 0 t x ∂μ‖ ≤ C := by
    refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all μ fun x => ?_)).trans_eq ?_
    · simpa using hC t x
    simp [Measure.real,hμ.1]
  rw [integral_sub (hi _ (hf.continuous ha.1)) (hi _ (hg.continuous hb.1)),
    hμ.logCost_integral hf ha.1 0 ht,hμ.logCost_integral hg hb.1 0 ht,
    sub_zero,sub_zero,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos ht] at h
  unfold t at h
  rw [div_mul_cancel₀ _ hd.ne'] at h
  linarith [le_abs_self C]

/-- Geometric pressure. -/
theorem geometric_pressure :
    @Flow.pressure M G.space _ _ G.model G.geometric = A.pressure (potential A) := by
  rw [G.pressure_eq]
  unfold Flow.pressure
  refine iSup_congr fun μ => iSup_congr fun h => ?_
  rw [Flow.energy,Flow.energy,G.integral_eq h]

/-- For Lemma A.5. Geometric equilibrium measures.
The variational inequalities hold for precisely the same measures. -/
theorem geometric_equilibrium (μ : Measure M) :
    @Flow.Equilibrium M G.space _ _ G.model G.geometric μ ↔ A.Equilibrium (potential A) μ := by
  rw [G.equilibrium_iff]
  have he (ν : Measure M) (h : A.Invariant ν) :
      A.energy G.geometric ν = A.energy (potential A) ν := by
    rw [Flow.energy,Flow.energy,G.integral_eq h]
  constructor
  · rintro ⟨_,hm,h⟩
    obtain ⟨α,K,ha,hf⟩ := potential_holder A
    refine ⟨⟨α,K,ha.1,ha.2,hf⟩,hm,fun ν hn => ?_⟩
    rw [← he _ hn,← he _ hm]
    exact h ν hn
  rintro ⟨_,hm,h⟩
  obtain ⟨α,K,ha,hf⟩ := G.geometric_holder
  refine ⟨⟨α,K,ha.1,ha.2,hf⟩,hm,fun ν hn => ?_⟩
  rw [he _ hn,he _ hm]
  exact h ν hn

end Flows.Anosov.Flow.AdaptedMetric

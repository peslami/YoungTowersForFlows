module

public import Flows.Anosov.Conformal.AppendixPlaques

/-! # Uniform mass bounds at arbitrary intrinsic radii -/

@[expose] public section
open Set Filter MeasureTheory Real Function Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {φ : M → ℝ} {α K a R P r σ t : ℝ}

namespace LeafDistance
variable {D E : LeafDistance A ℝ a} {L δ τ J : ℝ} {V : ℝ → Set ℝ} {d' : M → M → ℝ}
    {C : Set (LeafDistance A ℝ a)} {c B : ℝ≥0∞}

/-- One contraction time. Fix the initial and target radii
before choosing a translation, uniformly over all leaves. -/
theorem contraction_time (ha : 0 < a) (R : ℝ) (hτ : 0 < τ) :
    ∃ t : ℝ, 0 ≤ t ∧ exp (-a*t)*R < τ := by
  have he : Tendsto (fun t : ℝ => exp (-a*t) * R) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))).mul_const R
  exact ((eventually_ge_atTop (0:ℝ)).and (he.eventually (gt_mem_nhds hτ))).exists

/-- Positive mass at every fixed radius. Move the ball
forward to cover the ball with the known positive lower bound. -/
theorem MassBounds.lower {ha : 0 < a} (h : MassBounds C ha φ P r δ τ c B)
    (hφ : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hc : Translated C) (hR : 0 < R) :
    ∃ m : ℝ≥0∞, 0 < m ∧ ∀ D ∈ C, ∀ p, m ≤ D.leafMeasure ha φ P r (Metric.ball p R) := by
  obtain ⟨t,ht,he⟩ := contraction_time ha δ hR
  let F := ENNReal.ofReal (exp ((K+|P|)*|t|))
  have hf : F ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have hf' : F ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨F⁻¹ * c, ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hf') h.1.ne',?_⟩
  intro D hD p
  obtain ⟨E,hE,e,hp,hd⟩ := hc D hD t
  have hs : Metric.ball (e p) δ ⊆ e '' Metric.ball p R := by
    intro q hq
    refine ⟨e.symm q,?_,e.apply_symm_apply _⟩
    have he' := hd 0 (e.symm q) p
    rw [E.initial, zero_add, e.apply_symm_apply] at he'
    apply lt_trans (D.radius ht (he' ▸ Metric.mem_ball.mp hq : D.d t (e.symm q) p < δ)) he
  have hu := (h.2.2 E hE (e p)).1.trans ((measure_mono hs).trans
    (translate_upper hφ hα ha hr P t e hp hd Metric.isOpen_ball.measurableSet))
  refine le_trans (mul_le_mul_right hu F⁻¹) ?_
  change F⁻¹ * (F * _) ≤ _
  rw [← mul_assoc,ENNReal.inv_mul_cancel hf hf',one_mul]

/-- Finite mass at every fixed radius. Move the ball
backward into the ball with the known upper bound, and estimate its mass
under the inverse translation. -/
theorem MassBounds.upper {ha : 0 < a} (h : MassBounds C ha φ P r δ τ c B)
    (hφ : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hc : Translated C) (hτ : 0 < τ) (R : ℝ) :
    ∃ M' : ℝ≥0∞, M' ≠ ⊤ ∧ ∀ D ∈ C, ∀ p, D.leafMeasure ha φ P r (Metric.ball p R) ≤ M' := by
  obtain ⟨t,ht,he⟩ := contraction_time ha R hτ
  refine ⟨ENNReal.ofReal (exp ((K+|P|)*|t|)) * B,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.2.1,?_⟩
  intro D hD p
  obtain ⟨E,hE,e,hp,hd⟩ := hc D hD (-t)
  have hs : Metric.ball p R ⊆ e.symm '' Metric.ball (e p) τ := by
    intro q hq
    refine ⟨e q,?_,e.symm_apply_apply _⟩
    rw [Metric.mem_ball, ← E.initial, hd, zero_add]
    refine (D.contract (-t) 0 (by linarith) q p).trans_lt ?_
    rw [D.initial,zero_sub,neg_neg]
    exact (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hq) (exp_pos _)).trans he
  have hp' (q) : D.point (e.symm q) = A.act t (E.point q) := by
    rw [← e.apply_symm_apply q, hp, A.add, add_neg_cancel,A.zero,e.symm_apply_apply]
  have hd' (b p q) : D.d b (e.symm p) (e.symm q) = E.d (b + t) p q := by
    simpa using (hd (b + t) (e.symm p) (e.symm q)).symm
  exact (measure_mono hs).trans ((translate_upper hφ hα ha hr P t e.symm hp' hd'
    Metric.isOpen_ball.measurableSet).trans (mul_le_mul_right (h.2.2 E hE _).2 _))

/-- Bounded arcs. The estimate is uniform over the four
choices of endpoint inclusion. -/
theorem MassBounds.arcs {ha : 0 < a} (h : MassBounds C ha φ P r δ τ c B)
    (hφ : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hc : Translated C) (hτ : 0 < τ) (hR : 0 < R) :
    ∃ m M' : ℝ≥0∞, 0 < m ∧ M' ≠ ⊤ ∧ ∀ D ∈ C, ∀ u v : ℝ, R ≤ v-u → v-u ≤ R⁻¹ →
      ∀ Z : Set ℝ, Ioo u v ⊆ Z → Z ⊆ Icc u v →
      m ≤ D.leafMeasure ha φ P r Z ∧ D.leafMeasure ha φ P r Z ≤ M' := by
  obtain ⟨m,hm,h₁⟩ := h.lower hφ hα hr hc (half_pos hR)
  obtain ⟨M',hM,h₂⟩ := h.upper hφ hα hr hc hτ (R⁻¹+1)
  refine ⟨m,M',hm,hM,fun D hD u v hl hu Z hz hz' => ?_⟩
  refine ⟨(h₁ D hD ((u+v)/2)).trans (measure_mono (Subset.trans ?_ hz)),
    (measure_mono (hz'.trans ?_)).trans (h₂ D hD u)⟩
  · intro x hx
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hx
    constructor <;> linarith
  · rintro x ⟨hx,hx'⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith

end LeafDistance
end Flows.Anosov.Flow

module

public import Flows.Anosov.Conformal.AppendixArcs
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! # Strong leaf measures give zero mass to individual points -/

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

/-- Punctured ball under translation. An entire ball of
radius r/4 away from the translated center has a preimage inside the
punctured initial ball. Compare its weight to the weight at the center. -/
theorem punctured (hφ : HolderControl φ α K) (hα : 0 < α) (ha : 0 < a)
    (hr : 0 < r) (P : ℝ) (ht : 0 ≤ t) (e : ℝ ≃ₜ ℝ)
    (hp : ∀ p, E.point (e p) = A.act t (D.point p))
    (hd : ∀ b p q, E.d b (e p) (e q) = D.d (b+t) p q)
    (p : ℝ) (hR : exp (-a*t)*r < R) :
    E.leafMeasure ha φ P r (Metric.ball (e p + r/2) (r/4)) ≤
      (ENNReal.ofReal (exp (K / (a*α) * r^α)) *
        ENNReal.ofReal (exp (t*P - Visits.total A φ t (D.point p)))) *
        D.leafMeasure ha φ P r (Metric.ball p R \ {p}) := by
  let S := Metric.ball (e p + r/2) (r/4)
  let Z := e ⁻¹' S
  have hz : MeasurableSet Z := e.continuous.measurable Metric.isOpen_ball.measurableSet
  have hx (q : ℝ) (hq : q ∈ Z) : D.d t p q < r ∧ q ≠ p := by
    change e q ∈ Metric.ball (e p + r/2) (r/4) at hq
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hq
    have he := hd 0 p q
    rw [zero_add,E.initial,Real.dist_eq] at he
    constructor
    · rw [← he,abs_lt]
      constructor <;> linarith
    · rintro rfl
      linarith
  have hs : Z ⊆ Metric.ball p R \ {p} := by
    intro q hq
    rw [Set.mem_sdiff,Metric.mem_ball,dist_comm]
    exact ⟨(D.radius ht (hx q hq).1).trans hR,(hx q hq).2⟩
  refine le_trans ?_ (mul_le_mul_right (measure_mono hs) _)
  have he : e '' Z = S := image_preimage_eq _ e.surjective
  change E.leafMeasure ha φ P r S ≤ _
  rw [← he,translate_measure hφ hα ha hr P t e hp hd hz,← setLIntegral_const,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hz] with q hq
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have hb := (abs_le.mp (D.cost_distortion (P := P) hφ hα ha ht (hx q hq).1.le)).2
  unfold logCost at hb
  linarith only [hb]

/-- Comparison with all punctured neighborhoods. Multiply
by the mass at the center and use the translated singleton formula to
eliminate the varying weight. -/
theorem MassBounds.point_bound {ha : 0 < a} (h : MassBounds C ha φ P r δ τ c B)
    (hφ : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hc : Translated C) (hτ : 0 < τ) :
    ∃ m H : ℝ≥0∞, 0 < m ∧ H ≠ ⊤ ∧ ∀ D ∈ C, ∀ p : ℝ, ∀ R > 0,
      m * D.leafMeasure ha φ P r {p} ≤
        H * D.leafMeasure ha φ P r (Metric.ball p R \ {p}) := by
  obtain ⟨m,hm,hl⟩ := h.lower hφ hα hr hc (show 0 < r/4 by positivity)
  let F := ENNReal.ofReal (exp (K / (a*α) * r^α))
  refine ⟨m,F*B,hm,ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.2.1,?_⟩
  intro D hD p R hR
  obtain ⟨t,ht,he⟩ := contraction_time ha r hR
  obtain ⟨E,hE,e,hp,hd⟩ := hc D hD t
  let w := ENNReal.ofReal (exp (t*P - Visits.total A φ t (D.point p)))
  let μ := D.leafMeasure ha φ P r
  have h₁ : w * μ {p} ≤ B := by
    have hi := translate_measure hφ hα ha hr P t e hp hd (measurableSet_singleton p)
    rw [image_singleton,lintegral_singleton] at hi
    rw [show w * μ {p} = E.leafMeasure ha φ P r {e p} from hi.symm]
    exact (measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self hτ))).trans
      (h.2.2 E hE _).2
  have h₂ := (hl E hE (e p + r/2)).trans (punctured hφ hα ha hr P ht e hp hd p he)
  let S := Metric.ball p R \ {p}
  calc
    m * μ {p} ≤ F * w * μ S * μ {p} := mul_le_mul_left h₂ _
    _ = F * (w * μ {p}) * μ S := by ac_rfl
    _ ≤ F * B * μ S := mul_le_mul_left (mul_le_mul_right h₁ _) _

/-- Vanishing point masses. Finite mass in one ball gives
continuity from above on the punctured balls. -/
theorem MassBounds.null_singletons {ha : 0 < a} (h : MassBounds C ha φ P r δ τ c B)
    (hφ : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hc : Translated C) (hτ : 0 < τ) (hD : D ∈ C) :
    NullSingletonClass (D.leafMeasure ha φ P r) := by
  obtain ⟨m,H,hm,hH,hh⟩ := h.point_bound hφ hα hr hc hτ
  constructor
  intro p
  let μ := D.leafMeasure ha φ P r
  let S (v : ℝ) := Metric.ball p v \ {p}
  have he : (⋂ v > (0:ℝ), S v) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    have h₁ := mem_iInter₂.mp hq 1 zero_lt_one
    have h₂ : q ≠ p := h₁.2
    have h₃ := mem_iInter₂.mp hq (dist q p) (dist_pos.mpr h₂)
    exact (lt_irrefl _ (Metric.mem_ball.mp h₃.1))
  have ht : Tendsto (μ ∘ S) (𝓝[>] 0) (𝓝 (μ (⋂ v > (0:ℝ), S v))) := by
    refine tendsto_measure_biInter_gt (fun v _ =>
      (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton p)).nullMeasurableSet)
      (fun _ _ _ hu => sdiff_subset_sdiff_left (Metric.ball_subset_ball hu)) ?_
    exact ⟨τ,hτ,ne_top_of_le_ne_top h.2.1 ((measure_mono sdiff_subset).trans (h.2.2 D hD p).2)⟩
  rw [he,measure_empty] at ht
  have hl := ENNReal.Tendsto.const_mul (a := H) ht (Or.inr hH)
  rw [mul_zero] at hl
  have hw : m * μ {p} ≤ 0 := ge_of_tendsto hl
    (eventually_mem_nhdsWithin.mono fun v hv => hh D hD p v hv)
  exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hw)).resolve_left hm.ne'

end LeafDistance
end Flows.Anosov.Flow

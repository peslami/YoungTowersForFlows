module

public import Flows.Anosov.Equilibrium.AppendixGeometricBall

/-! # Length and the geometric potential on a strong unstable leaf -/

@[expose] public section
open Set Filter MeasureTheory Real Metric Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a r t : ℝ} {D : LeafDistance A ℝ a}

/-- Cost and length.
Multiplying a radius by a fixed positive constant changes its closed interval
length by the same factor. -/
theorem interval_cost {b : ℝ} (hb : 0 < b) (w : ℝ) :
    ENNReal.ofReal ((2*b)⁻¹) * ENNReal.ofReal (2 * (b*w)) = ENNReal.ofReal w := by
  rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc 2,inv_mul_cancel_left₀ (by positivity)]

/-- Length comparison.
The same two positive constants work for every leaf in arclength coordinates
and every Borel set. The upper bound uses an efficient cover of the initial set
by intervals inscribed in terminal balls of sufficiently long duration. -/
theorem geometric_length (A : Flow M) (ha : 0 < a) (hr : 0 < r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D : LeafDistance A ℝ a, D.ArcTranslation →
      ∀ Z : Set ℝ, MeasurableSet Z →
        ENNReal.ofReal c * volume Z ≤ D.leafMeasure ha (potential A) 0 r Z ∧
        D.leafMeasure ha (potential A) 0 r Z ≤ ENNReal.ofReal C * volume Z := by
  obtain ⟨l,L,hl,hL,h⟩ := geometric_balls A ha hr
  refine ⟨(2*L)⁻¹,(2*l)⁻¹,by positivity,by positivity,?_⟩
  intro D hd Z hz
  rw [D.measure_eq ha hz]
  constructor
  · apply TimedCover.length_lower
    rintro ⟨x,t⟩ ht
    refine (mul_le_mul_right (measure_mono (h D hd x t ht).2) _).trans_eq ?_
    rw [Real.volume_ball]
    exact interval_cost hL _
  apply TimedCover.length_upper _ ENNReal.ofReal_ne_top
  intro T x δ hδ
  have hg : Tendsto (fun t : ℝ => exp (-a*t) * r) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))).mul_const r
  obtain ⟨t,ht,hT,hs⟩ := ((eventually_ge_atTop 0).and
    ((eventually_ge_atTop T).and (hg.eventually (gt_mem_nhds hδ)))).exists
  let b := l * D.geometricWeight x t
  have hb : 0 < b := mul_pos hl (exp_pos _)
  have hi := (h D hd x t ht).1
  have he : dist (x+b) x = b := by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hb]
  have hb' : D.d t x (x+b) < r := hi (mem_closedBall.mpr he.le)
  have hh := (D.radius ht hb').trans hs
  rw [dist_comm,he] at hh
  refine ⟨b,⟨hb,hh⟩,(x,t),hT,hi,?_⟩
  rw [Real.volume_closedBall]
  exact (interval_cost hl _).ge

end Flows.Anosov.Flow.LeafDistance

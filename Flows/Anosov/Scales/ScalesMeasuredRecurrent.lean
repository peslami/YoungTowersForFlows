module

public import Flows.Anosov.Scales.ScalesPlateau
public import Flows.Anosov.Visits.VisitsMeasuredVisits
public import Flows.Anosov.Visits.VisitsDivergenceHolder

/-! # Recurrent points in the measured atlas -/

@[expose] public section
open Set Metric Real Filter MeasureTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {P : Parameters A} {x : M} {F : M → ℝ} {δ : ℝ}
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ]

omit [Measure.IsOpenPosMeasure μ] [IsFiniteMeasure μ] [ChartedSpace Space M] in
/-- Visit of an open neighborhood.
Use its indicator to localize the positive set. -/
theorem indicator_visit {U : Set M} (hu : IsOpen U) (hx : x ∈ U) :
    ∃ χ : M → ℝ, Visit χ ∧ (∀ᶠ y in 𝓝 x, 0 < χ y) ∧ ∀ y ∉ U, χ y = 0 := by
  classical
  refine ⟨U.indicator (fun _ => 1),⟨measurable_const.indicator hu.measurableSet,?_⟩,?_,?_⟩
  · intro y
    by_cases hy : y ∈ U <;> simp [hy]
  · filter_upwards [hu.mem_nhds hx] with y hy using by simp [hy]
  exact fun y hy => indicator_of_notMem hy _

/-- Recurrent points with uniform growth.
Choose the constant before shrinking the neighborhood. -/
theorem measured_recurrent (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ)
    (hμ : μ univ = 1) (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hn : (∫ p, Visits.signed (divergence h) δ true p ∂μ) < 0)
    (hx : improper A (Visits.signed (divergence h) δ true) x ≠ ∞) :
    ∃ C > 0, ∀ U : Set M, IsOpen U → x ∈ U →
      ∃ p ∈ U, Late A p ∧ ∀ i : ℕ, h.jac i p ≤ C * exp (δ*i) := by
  let F := Visits.signed (divergence h) δ true
  obtain ⟨ha,L,hL⟩ := divergence_holder h hd
  have hF := signed_holder hL δ true
  obtain ⟨K,φ,hφ,hz,hx'⟩ := plateau_at (hF.continuous zero_lt_one) hx
  obtain ⟨C,hC,hg⟩ := cutoff_growth h ha (hL.continuous zero_lt_one) δ hz
  refine ⟨C,hC,?_⟩
  intro U hu hU
  obtain ⟨χ,hχ,hw,hχ'⟩ := indicator_visit hu hU
  have hpos := measured_visits B hp he hμ zero_lt_one hF hn hφ hx hx' χ hχ hw
  by_contra! hbad
  have hzero : visits A F χ φ =ᵐ[μ] fun _ => (0:ℝ) := by
    filter_upwards [late_ae hp he] with p hl
    by_cases h₀ : p ∈ U
    · have hz : φ (reciprocal A F p) = 0 := by
        refine le_antisymm (le_of_not_gt ?_) (hφ.range _ (reciprocal_nonneg A F p)).1
        intro ht
        obtain ⟨i,hi⟩ := hbad p h₀ hl
        exact hi.not_ge (hg p ht i)
      simp [visits,hz]
    simp [visits,hχ' p h₀]
  exact hpos.ne' ((integral_congr_ae hzero).trans (integral_zero M ℝ))

end Flows.Anosov.Scales

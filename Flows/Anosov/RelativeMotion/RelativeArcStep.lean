module

public import Flows.Anosov.RelativeMotion.RelativeArcVanish
public import Flows.Anosov.RelativeMotion.RelativeRealize
public import Mathlib.Analysis.Convex.Measure

/-! # Vanishing on a full measure set of labels -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Relative
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {V : Volume M} {h : Reference A V}
    {R : TestArc P} {x G l δ K : ℝ} {T : Chain A}

/-- Admissibility from stopping.
Use the given summable majorant and a uniform time bound. -/
theorem Parameters.from_stops (P : Parameters A) (h : Reference A V) (H : ℝ) :
    ∃ G > 0, ∀ R : TestArc P, |R.s| ≤ H → ∀ u ∈ R.I, ∀ S : Chain A, ∀ b : ℝ,
      Stops P R.U S u (Icc R.a R.b) b →
      Summable (fun i : ℕ => P.q^i * h.jac i (R.point u)) → R.AtLabel h u G b S := by
  obtain ⟨G,hG,hg⟩ := P.at_reference h (H+2)
  refine ⟨G,hG,?_⟩
  intro R hR u hu S b hs hf
  have hy := Ioo_subset_Icc_self (R.inside R.label)
  refine ⟨hu,hf,hs,hy,isCompact_Icc,R.profile.continuous _ hu,?_⟩
  intro n D
  rw [R.point_eq]
  exact hg R.U R.I _ R.y R.W R.profile hy u hu _
    ((abs_add_le _ _).trans (add_le_add hR
      (arc_height (U := R.U) (R.inner hu) (R.full hy)).le)) n D (S.cut n)

/-- Absence of a nonzero test.
Approximate the given label by labels with controlled tails. -/
theorem TestArc.AtLabel.no_test (hx : R.AtLabel h x G l T)
    (hne : ∀ m : ℕ, ∀ N ∈ 𝓝 x, ∃ u ∈ N, R.control h δ x u K m)
    (hprefix : ∀ n : ℕ, ∀ᶠ u in 𝓝 x, R.control h δ x u K n →
      ∃ S, T.Agree S n ∧ R.AtLabel h u G l S)
    (hw : ∀ v, ¬ R.ForwardWitness h δ v) :
    ¬ R.detected x (T.linearPart R.U (R.W x) x R.y) := by
  choose u hu hk using fun n : ℕ =>
    hne n _ (inter_mem (ball_mem_nhds x (show 0 < 1 / ((n:ℝ)+1) by positivity))
      (hprefix n))
  choose S ha hi using fun n => (hu n).2 (hk n)
  have ht : Tendsto u atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)] with n hn
    exact (mem_ball.mp (hu n).1).trans hn
  exact hx.vanish ht hi ha hk hw

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]

/-- Vanishing almost everywhere.
Retain the initial disks and compare the series for almost every interior label. -/
theorem Parameters.vanish_ae (P : Parameters A) (H : ℝ) :
    ∃ σ > 0, ∀ (h : Reference A V),
    (∀ b : Flow.Chart M, Flow.Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target) →
    ∃ G l : ℝ, 0 < G ∧ 0 < l ∧
    ∀ δ : ℝ, P.q ≤ exp (-δ) →
    (∀ U ∈ P.s, Nonempty (MeasuredBox μ U)) →
    (∀ t, MeasurePreserving (A.act t) μ μ) → Visits.Ergodic A μ → μ univ = 1 →
    (∫ p, Visits.signed (divergence h) δ true p ∂μ) < 0 →
    ∀ R : TestArc P, |R.s| ≤ H → Icc R.a R.b ⊆ ball R.y σ →
    (∀ x, ¬ R.ForwardWitness h δ x) →
    ∀ᵐ x ∂volume.restrict R.I, ∃ T : Chain A, R.AtLabel h x G l T ∧
      ¬ R.detected x (T.linearPart R.U (R.W x) x R.y) := by
  obtain ⟨r,hr,hr',ht⟩ := P.retain
  obtain ⟨σ,l,hσ,hl,hs⟩ := P.prepared_stops hr hr'
  refine ⟨σ,hσ,?_⟩
  intro h hd
  obtain ⟨G,hG,hg⟩ := P.from_stops h H
  refine ⟨G,l,hG,hl,?_⟩
  intro δ hq hB hp he hμ hn R hH hσ' hw

  let B := fun U (hU : U ∈ P.s) => (hB U hU).some
  obtain ⟨_,_,ha⟩ := P.arc_series h R.U H P.positive.le P.decay R.chart
  have hconv : Convex ℝ R.I := convex_iff_ordConnected.mpr R.first
  have hmem : ∀ᵐ x ∂volume.restrict R.I, x ∈ interior R.I := by
    rw [← Measure.restrict_congr_set (interior_ae_eq_of_null_frontier (hconv.addHaar_frontier volume))]
    exact ae_restrict_mem isOpen_interior.measurableSet
  filter_upwards [hmem,(ha R rfl hH).2] with x hi hsum
  have hx := interior_subset hi
  have hy := Ioo_subset_Icc_self (R.inside R.label)
  obtain ⟨T,hT,hprefix⟩ := ht R.U R.chart _ (R.inner hx) _ (R.full hy)
  have build (u) (hu : u ∈ R.I) (S : Chain A)
      (hu' : S.Prepared P R.U (Flow.disk R.U.b (u,R.y)) hr') :=
    hg R hH u hu S l
      (hs R.U R.chart u (R.inner hu) R.y (R.full hy) S hu' _ R.full hy hσ')
  have hL := build x hx T hT hsum
  obtain ⟨K,hK,hne⟩ := TestArc.control_near B hp he hμ h hd hq hn hl hL hi
  refine ⟨T,hL,hL.no_test hne ?_ hw⟩
  obtain ⟨h₁,h₂⟩ := divergence_regular h hd
  intro n
  filter_upwards [hprefix n] with u hu hc
  obtain ⟨S,hS,hS'⟩ := hu
  exact ⟨S,hS,build u hc.1 S hS' ((jac_growth h h₁ h₂.continuous hc.2.1).2
    P.q ⟨P.positive.le,hq⟩)⟩

end Flows.Anosov.Relative

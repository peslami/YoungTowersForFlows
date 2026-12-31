module

public import Flows.Anosov.Visits.VisitsStableNearby
public import Mathlib.MeasureTheory.Measure.Support

/-! # Neighborhoods of short reference arcs -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology NNReal
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    {F χ : M → ℝ} {K : ℝ≥0} {φ : ℝ → ℝ} {B H η a τ C : ℝ}
open Flow Transverse Metric
variable {b : Chart M} {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ} {G : ℝ × ℝ → ℝ}
    {c L r : ℝ} {Q : Set ℝ} {U : Set M}

/-- Measurability on the reference arc.
Read the strong unstable origin in the original chart. -/
theorem reference_measurable (R : Heights A b) (hi : Q ⊆ R.I) (hq : MeasurableSet Q) :
    AEMeasurable (fun x => R.oU x R.d) (ν.restrict Q) := by
  obtain ⟨g,hg,hg'⟩ := strong_extension R
  have hm : Measurable (fun x => g ((x,R.d),0)) :=
    hg.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  apply hm.aemeasurable.congr
  filter_upwards [ae_restrict_mem hq] with x hx
  exact (hg' (show ((x,R.d),(0:ℝ)) ∈ (R.I ×ˢ R.J) ×ˢ univ from
    ⟨⟨hi hx,R.hd⟩,mem_univ _⟩)).trans (A.zero _)

variable [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ]

/-- Neighborhoods at every small label scale.
Use the support condition to obtain positive stable mass. -/
theorem neighborhood_near (R : Heights A b) (h₀ : R.h = 0)
    (hb : InBox μ b m) (hd : Density m ν σ R.I R.J G a L)
    (hp : R.d ∈ (σ.restrict R.J).support)
    (hu : U ∈ 𝓝 (disk b (R.a,R.d))) (hr : 0 < r) (hC : 0 < C)
    (hs : ∀ s, 0 ≤ s → Plante.Contracts A A.stable s (C*exp (-c*s))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Q ⊆ R.I, MeasurableSet Q → ν Q ≠ 0 → Q ⊆ ball R.a ε →
      Nonempty (ArcNeighborhood A μ (arcMeasure ν Q (fun x => R.oU x R.d)) U r c) := by
  obtain ⟨ε,he,ht⟩ := Metric.mem_nhds_iff.mp (stable_near R h₀ hu hr hC hs)
  refine ⟨ε,he,?_⟩
  intro Q hi hq hν hQ
  have hv := (Measure.mem_support_iff_forall _).mp hp _ (ball_mem_nhds R.d he)
  rw [Measure.restrict_apply isOpen_ball.measurableSet] at hv
  have hj : MeasurableSet R.J := R.second.measurableSet
  have hz : ∀ w ∈ ((Q ×ˢ (ball R.d ε ∩ R.J)) ×ˢ ball (0:ℝ) ε),
      w ∈ ball ((R.a,R.d),(0:ℝ)) ε := by
    intro w hw
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq]
    exact max_lt (max_lt (hQ hw.1.1) hw.1.2.1) hw.2
  exact ⟨⟨b,R,m,ν,σ,G,a,L,hb,hd,Q,
    ball R.d ε ∩ R.J,ball 0 ε,fun x => R.oU x R.d,hi,inter_subset_right,hq,
    isOpen_ball.measurableSet.inter hj,isOpen_ball.measurableSet,hν,hv.ne',
    (measure_ball_pos volume _ he).ne',fun _ hw => (ht (hz _ hw)).1,
    reference_measurable R hi hq,rfl,fun _ hw => (ht (hz _ hw)).2.1,
    fun _ hw => (ht (hz _ hw)).2.2⟩⟩

end Flows.Anosov.Visits

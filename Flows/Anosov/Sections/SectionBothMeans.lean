module

public import Flows.Anosov.Sections.SectionFullSupport

/-! # Common limits of forward and backward averages -/

@[expose] public section
open Set MeasureTheory Filter Real Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F : M → ℝ} {B : ℝ}

/-- A common sequence of averaging times.
For each time separately use invariance of the limiting function.
The backward averages then converge in measure along the forward sequence. -/
theorem both_means (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hF : Continuous F) (hb : ∀ x, |F x| ≤ B) :
    ∃ (g : M → ℝ) (u : ℕ → ℝ), Measurable g ∧ (∀ n, 0 < u n) ∧ Tendsto u atTop atTop ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => mean A F (u n) x) atTop (𝓝 (g x)) ∧
        Tendsto (fun n => mean A F (u n) (A.act (-u n) x)) atTop (𝓝 (g x)) := by
  obtain ⟨g,u,hp,hu,hg⟩ := subsequence ht hF hb
  have hi := invariant ht hF hb hp hu hg
  have hm (n : ℕ) := (mean_continuous A hF (u n)).measurable
  have h := tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable) hg
  have hr : TendstoInMeasure μ (fun n x => mean A F (u n) (A.act (-u n) x)) atTop g := by
    intro ε he
    refine (h ε he).congr (fun n => ?_)
    have hs := measurableSet_le (measurable_const (a := ε))
      ((hm n).edist (Lp.stronglyMeasurable g).measurable)
    rw [← (ht (-u n)).measure_preimage hs.nullMeasurableSet]
    apply measure_congr
    filter_upwards [hi (-u n)] with x hx
    simp only [mem_preimage,mem_ofPred_eq,hx]
  obtain ⟨k,hk,hk'⟩ := hr.exists_seq_tendsto_ae
  refine ⟨g,u ∘ k,(Lp.stronglyMeasurable g).measurable,fun i => hp _,hu.comp hk.tendsto_atTop,?_⟩
  filter_upwards [hg,hk'] with x hx hx'
  exact ⟨hx.comp hk.tendsto_atTop,hx'⟩

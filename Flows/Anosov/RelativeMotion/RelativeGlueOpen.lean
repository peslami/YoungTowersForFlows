module

public import Flows.Anosov.RelativeMotion.RelativeInvariantLocal
public import Flows.Anosov.RelativeMotion.RelativeLiftDisk

/-! # Gluing measurable functions -/

@[expose] public section
open Set Metric Filter MeasureTheory
noncomputable section
namespace Flows.Anosov.Relative
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    {ι : Type} {s : ι → Set M} {f : ι → M → ℝ}

/-- Finite gluing.
Require agreement almost everywhere on each overlap. -/
theorem glue_finset (ho : ∀ i, IsOpen (s i)) (hm : ∀ i, Measurable (f i))
    (ha : ∀ i j, ∀ᵐ p ∂μ, p ∈ s i ∩ s j → f i p = f j p) (t : Finset ι) :
    ∃ g : M → ℝ, Measurable g ∧ ∀ i, ∀ᵐ p ∂μ,
      p ∈ s i → p ∈ ⋃ j ∈ t, s j → g p = f i p := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,measurable_const,fun _ => ae_of_all _ ?_⟩
    simp
  | @insert j t _ ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨(s j).piecewise (f j) g,(hm j).piecewise (ho j).measurableSet hg,?_⟩
    intro i
    filter_upwards [ha j i,h i] with p hp hp' hi ht
    by_cases hj : p ∈ s j
    · simp [hj]
      exact hp ⟨hj,hi⟩
    simp [hj]
    exact hp' hi (by simpa [hj] using ht)

/-- Gluing on an open cover.
Take a finite subcover and compare with each original function. -/
theorem glue_open [CompactSpace M] (ho : ∀ i, IsOpen (s i)) (hm : ∀ i, Measurable (f i))
    (ha : ∀ i j, ∀ᵐ p ∂μ, p ∈ s i ∩ s j → f i p = f j p)
    (hc : ∀ p, ∃ i, p ∈ s i) :
    ∃ g : M → ℝ, Measurable g ∧ ∀ i, ∀ᵐ p ∂μ, p ∈ s i → g p = f i p := by
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover s ho (fun p _ => mem_iUnion.mpr (hc p))
  obtain ⟨g,hg,h⟩ := glue_finset ho hm ha t
  exact ⟨g,hg,fun i => (h i).mono fun p hp hi => hp hi (ht (mem_univ p))⟩

end Flows.Anosov.Relative

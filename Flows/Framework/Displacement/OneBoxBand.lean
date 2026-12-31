module

public import Flows.Framework.Displacement.DisplacementBands

/-! # The full rectangle as a family of boxes -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
namespace Boxes
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {ν : Measure X} {m : Measure Y}
    {Z : Set X} {W : Set (X → ℝ≥0∞)} {C c γ b β α r ρ : ℝ}

/-- One box. There are no exceptional
points, and the gauge is independent of the past. -/
def one (d : X → X → ℝ≥0∞) : Data X Y :=
  ⟨{(univ,univ)},fun x z _ => d x z,∅⟩

/-- Full past restriction. The normalized
restriction to the entire space is the original marginal. -/
theorem past_univ (hm : m univ = 1) : pastMeasure m univ = m := by
  simp [pastMeasure,hm]

variable {d : X → X → ℝ≥0∞} (h : SingleBoxConclusion B ν m Z W β C c γ b d)
include h

/-- Pair estimates in the full rectangle.
The exact contraction bounds allow any nonnegative additive error. -/
theorem one_pair (hC : 1 ≤ C) (x z : X) : Pair B m (one d) C b β r x z where
  bound _ _ _ _ := Eventually.of_forall fun y _ => Eventually.of_forall fun v _ =>
    (h.bound x z y v).trans (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr hC))
  strip i := Eventually.of_forall fun y =>
    (h.coherence.strip i x z y).trans le_self_add
  change i _ _ _ _ := Eventually.of_forall fun y _ => Eventually.of_forall fun v _ =>
    (h.coherence.change i x z y v).trans le_self_add
  separation := Eventually.of_forall fun _ _ => Or.inl ⟨(univ,univ),by simp [one]⟩

/-- All bands for the single box. The endpoint
measures and size constant are unchanged. -/
theorem one_bands (hC : 1 ≤ C) (hn : ν univ = 1) (hm : m univ = 1) (α : ℝ) :
    SmallDyadic fun r => Band B ν m Z W C c γ b β α r (one d) := by
  obtain ⟨δ,hδ,hs⟩ := h.size
  refine ⟨δ,hδ,fun r hr hrδ hd => ?_⟩
  have hp := one_pair (r := r) h hC
  refine ⟨?_,Eventually.of_forall fun x => Eventually.of_forall (hp x),?_⟩
  · refine ⟨countable_singleton _,?_,?_,?_,?_,?_,?_⟩
    · simp [one]
    · simp [one,hn,hm]
    · simp [one]
    · exact h.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    · simp [one,Data.covered]
    · simp [one]
  · intro ρ hρ hb P hP
    obtain ⟨σ,he,hg⟩ := hs r hr hrδ hd ρ hρ hb
    obtain rfl : P = (univ,univ) := hP
    refine ⟨σ,?_,by simp,?_,Eventually.of_forall fun z => Eventually.of_forall fun t =>
      ⟨fun _ => hp _ _,fun _ => hp _ _⟩⟩
    · simpa only [past_univ hm,inter_univ] using he
    · simp only [inter_univ,Measure.restrict_univ]
      exact hg.mono fun _ hz => hz.mono fun _ ht => Eventually.of_forall ht

end Boxes
end Flows.Framework

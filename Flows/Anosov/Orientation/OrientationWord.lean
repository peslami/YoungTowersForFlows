module

public import Flows.Anosov.Orientation.OrientationPull
public import Mathlib.Analysis.Subadditive

/-! # Finite itineraries of a partition -/

@[expose] public section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace Space M]
    (A : Flow M) {μ : Measure M} [IsFiniteMeasure μ] (q : Partition M)

/-- Itinerary of a point.
Read consecutive labels under the time-one map. -/
def word (n : ℕ) (x : M) (i : Fin n) := q.code ((A.act 1)^[i.val] x)

/-- Measurability of the itinerary.
Use the coordinate maps of the finite word. -/
theorem measurable_word (n : ℕ) : Measurable (A.word q n) :=
  Measurable.of_eval fun i => q.measurable.comp
    ((A.spatial 1).continuous.measurable.iterate i.val)

omit [BorelSpace M] [IsFiniteMeasure μ] in
/-- Entropy of itineraries.
Identify the word partition with the time refinement. -/
theorem word_entropy (μ : Measure M) (n : ℕ) :
    A.refinedEntropy μ q n = Cells.H μ (A.word q n) := by
  apply Finset.sum_congr rfl
  intro w _
  have he : {x | ∀ i : Fin n, q.code ((A.act 1)^[i.val] x) = w i} =
      A.word q n ⁻¹' {w} := Set.ext fun x => funext_iff.symm
  simp only [he,Cells.mass]

omit [BorelSpace M] in
/-- Concatenation of itineraries.
Combine equality of adjacent subwords into equality of the full word. -/
theorem pair_word (m n : ℕ) (x y : M) (h : A.word q m x = A.word q m y)
    (h' : A.word q n ((A.act 1)^[m] x) = A.word q n ((A.act 1)^[m] y)) :
    A.word q (m+n) x = A.word q (m+n) y := by
  funext i
  by_cases hi : i.val < m
  · exact congrFun h ⟨i.val,hi⟩
  have he := congrFun h' ⟨i.val-m,by omega⟩
  simp only [word,← Function.iterate_add_apply,Nat.sub_add_cancel (le_of_not_gt hi)] at he
  exact he

/-- Subadditivity in word length.
Use invariance and the common refinement estimate. -/
theorem subadditive (hμ : μ univ = 1) (hi : MeasurePreserving (A.act 1) μ μ) :
    Subadditive (A.refinedEntropy μ q) := by
  intro m n
  simp only [word_entropy]
  let g := A.word q n ∘ (A.act 1)^[m]
  have hg : Measurable g := (A.measurable_word q n).comp (hi.iterate m).measurable
  rw [← Cells.pull (hi.iterate m) (A.measurable_word q n)]
  refine le_trans ?_ (Cells.pair hμ (A.measurable_word q m) hg)
  apply Cells.mono (A.measurable_word q _) ((A.measurable_word q m).prodMk hg)
  exact fun x y he => A.pair_word q _ _ x y (congrArg Prod.fst he) (congrArg Prod.snd he)

end Flows.Anosov.Flow

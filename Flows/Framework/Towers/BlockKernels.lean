module

public import Flows.Framework.Towers.BlockPasts

/-! # Conditional measures of block pasts

Expanding the tuples preserves both the composed stable map and
the weight. The cylinder equations therefore determine the grouped
measure at each fixed future.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
namespace Past
open PiNat
variable (B : BranchData X Y ι) (q : ι → X → ℝ) (F : X → X) {k : ℕ}

/-- Expanded stable map. Concatenation of words
corresponds to composition of the past maps. -/
theorem prefix_blocks (w : List (Fin k → ι)) (v : Y) :
    (B.block F k).prefix w v = B.prefix (w.map List.ofFn).flatten v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change B.prefix (List.ofFn i) ((B.block F k).prefix w v) = _
    rw [ih]
    simp [BranchData.prefix,List.foldr_append]

/-- Expanded weights. After the first tuple the
remaining product begins at the future of its inverse word. -/
theorem weight_blocks (w : List (Fin k → ι)) (x : X) :
    weight (B.block F k) (blockWeight B q k) w x =
      weight B q (w.map List.ofFn).flatten x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [weight,ih,List.map_cons,List.flatten_cons,weight_append]
    rfl

end Past
namespace NaturalExtension
open PiNat
variable [MeasurableSpace X] [MetricSpace X] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] [Nonempty ι]
    {B : BranchData X Y ι} {q : ι → X → ℝ} {F : X → X} {A : ι → Set X}
    {μ : Measure X} {ζ : ℝ} {k : ℕ} (E : NaturalExtension B q F A μ ζ)
    (G : NaturalExtension (B.block F k) (blockWeight B q k) (F^[k]) (blockStrip F A k) μ ζ)

/-- Regrouped kernels. The measure of every
cylinder agrees after grouping, at every future. -/
theorem blocks_kernel (hk : 0 < k) (x : X) :
    MeasurePreserving (blocks k) (E.K x) (G.K x) := by
  have hm : Measurable (blocks k (ι := ι)) := (regroup hk).measurable
  let _ : IsFiniteMeasure (E.K x) := ⟨by rw [E.normalized]; exact ENNReal.one_lt_top⟩
  refine ⟨hm,Past.measure_ext fun v n => ?_⟩
  obtain ⟨u,rfl⟩ := (show Surjective (blocks k (ι := ι)) from (regroup hk).surjective) v
  rw [Measure.map_apply hm (measurable_cylinder _ _),blocks_cylinder hk,
    E.cylinders,G.cylinders,weight_blocks,expand_blocks]

end NaturalExtension
end Flows.Framework

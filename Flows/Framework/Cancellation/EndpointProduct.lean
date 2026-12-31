module

public import Flows.Framework.Cancellation.WitnessJoint

/-! # Adding a restricted past to the witness measures -/

@[expose] public section
open MeasureTheory Filter Set Function
open scoped ENNReal
namespace Flows.Framework
noncomputable section
variable {X Y A I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
    {ν : Measure X} {m : Measure Y} {n : Measure A} {L : ℝ≥0∞}

/-- Adding a restricted past.
A marginal bound on the future factor extends to the
whole box by taking the product with the restricted past. -/
theorem endpoint_prod [SFinite m] [SFinite ν] {f : A → X} (hf : Measurable f)
    {U : Set X} (hn : n.map f ≤ L • ν.restrict U) (S : Set Y) :
    (n.prod (m.restrict S)).map (Prod.map f id) ≤ L • (ν.prod m).restrict (U ×ˢ S) := by
  have he := Measure.map_prod_map n (m.restrict S) hf measurable_id
  rw [Measure.map_id] at he
  rw [← he,← Measure.prod_restrict,← Measure.prod_smul_left]
  exact Measure.prod_mono hn le_rfl

/-- Restriction before projection.
Restricting to a factor tail affects only the first measure
in the product. -/
theorem tail_prod [SFinite n] [SFinite m] (S : Set A) :
    (n.prod m).restrict (Prod.fst ⁻¹' S) = (n.restrict S).prod m := by
  rw [show Prod.fst ⁻¹' S = S ×ˢ (univ : Set Y) by ext; simp [mem_preimage],
    ← Measure.prod_restrict,Measure.restrict_univ]

/-- Sum over disjoint boxes.
The bounds use the same coefficient, so the sum over the
boxes costs no factor depending on their number. -/
theorem endpoint_sum [Countable I] {S : I → Set X} {q : I → Measure A}
    {f : A → X} (hf : Measurable f)
    (hs : ∀ i, MeasurableSet (S i)) (hd : Pairwise (onFun Disjoint S))
    (hq : ∀ i, (q i).map f ≤ L • ν.restrict (S i)) :
    (Measure.sum q).map f ≤ L • ν := by
  rw [Measure.map_sum hf.aemeasurable]
  apply Measure.le_iff.mpr
  intro E hE
  rw [Measure.sum_apply _ hE,smul_apply,smul_eq_mul]
  calc
    _ ≤ ∑' i, L * ν.restrict (S i) E := tsum_le_tsum fun i => hq i E
    _ = L * ν.restrict (⋃ i, S i) E := by
      rw [Measure.restrict_iUnion hd hs,Measure.sum_apply _ hE,ENNReal.tsum_mul_left]
    _ ≤ _ := mul_le_mul_right (Measure.restrict_le_self E) _

end
end Flows.Framework

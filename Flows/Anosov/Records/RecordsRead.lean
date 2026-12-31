module

public import Flows.Anosov.Records.RecordsTriples

/-! # Reading the stopping measure -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records.Stopping
variable {X I : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    (P : Stopping ν I) {E F : Set X} {G : Set ℝ}

open Classical in
/-- Rectangle formula.
Evaluate the triple measure on three measurable factors. -/
theorem read (M : ℝ) (he : MeasurableSet E) (hf : MeasurableSet F)
    (hg : MeasurableSet G) :
    P.triples M (E ×ˢ F ×ˢ G) =
      if M ∈ G then ∑' i, P.weight i * (P.arc i E * P.arc i F) else 0 := by
  classical
  have hm : Measurable (fun p : X × X => (p.1,p.2,M)) := by fun_prop
  have hs := he.prod (hf.prod hg)
  rw [triples,Measure.sum_apply _ hs]
  split_ifs with h
  · have ha : (fun p : X × X => (p.1,p.2,M)) ⁻¹' (E ×ˢ F ×ˢ G) = E ×ˢ F := by
      ext p; simp [h]
    refine tsum_congr fun i => ?_
    have := P.arc_finite i
    rw [smul_apply,smul_eq_mul,Measure.map_apply hm hs,ha,Measure.prod_prod]
  have ha : (fun p : X × X => (p.1,p.2,M)) ⁻¹' (E ×ˢ F ×ˢ G) = ∅ := by
    ext p; simp [h]
  simp only [smul_apply,smul_eq_mul,Measure.map_apply hm hs,ha,measure_empty,mul_zero,tsum_zero]

/-- Equal coordinate marginals.
Keep the condition on the multiplier fixed. -/
theorem equal_marginals (M : ℝ) (he : MeasurableSet E) (hg : MeasurableSet G) :
    P.triples M (E ×ˢ univ ×ˢ G) = P.triples M (univ ×ˢ E ×ˢ G) := by
  rw [P.read M he MeasurableSet.univ hg,P.read M MeasurableSet.univ he hg]
  simp only [P.arc_mass,mul_one,one_mul]

omit [IsFiniteMeasure ν] in
/-- Measurability in the starting label.
Use the countable indexing of the stopping families. -/
theorem measurable_triples {J : Type} [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {ι : J → Type} (D : ∀ j, Stopping ν (ι j))
    (M : J → ℝ) {label : X → J} (h : Measurable label) :
    Measurable (fun x => (D (label x)).triples (M (label x))) :=
  (measurable_of_countable (fun j => (D j).triples (M j))).comp h

end Flows.Anosov.Records.Stopping

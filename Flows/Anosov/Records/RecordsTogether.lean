module

public import Flows.Anosov.Records.RecordsMarginal

/-! # Location of both coordinates -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal Function
noncomputable section
namespace Flows.Anosov.Records.Stopping
variable {X I : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    (P : Stopping ν I) {E F : Set X} {G : Set ℝ}

/-- Common stopping piece.
Read the multiplier and both labels on the same full measure set. -/
theorem together [Countable I] (M : ℝ) :
    ∀ᵐ p ∂P.triples M, ∃ i, p.1 ∈ P.piece i ∧ p.2.1 ∈ P.piece i ∧ p.2.2 = M := by
  rw [triples,Measure.ae_sum_iff]
  intro i
  refine Measure.ae_smul_measure ?_ _
  have := P.arc_finite i
  have hm : Measurable (fun p : X × X => (p.1,p.2,M)) := by fun_prop
  have ha : ∀ᵐ x ∂P.arc i, x ∈ P.piece i :=
    Measure.ae_smul_measure (ae_restrict_mem (P.sets i)) _
  let S := P.piece i ×ˢ P.piece i ×ˢ ({M} : Set ℝ)
  have hs : MeasurableSet S := (P.sets i).prod ((P.sets i).prod (measurableSet_singleton M))
  have he : ∀ᵐ p ∂((P.arc i).prod (P.arc i)).map (fun p => (p.1,p.2,M)), p ∈ S := by
    apply (ae_map_iff hm.aemeasurable hs).mpr
    apply (Measure.ae_prod_iff_ae_ae (hm hs)).mpr
    filter_upwards [ha] with x hx
    filter_upwards [ha] with y hy
    exact ⟨hx,hy,rfl⟩
  exact he.mono fun _ hp => ⟨i,hp⟩

end Flows.Anosov.Records.Stopping

module

public import Flows.Anosov.Records.RecordsLabels

/-! # Inserting the starting point -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
variable {X J : Type} [MeasurableSpace X] {ν : Measure X} {ι : J → Type}
    (D : ∀ j, Stopping ν (ι j)) (M : J → ℝ) {label : X → J}

/-- Measure at a fixed starting label.
Adjoin the given point to each triple. -/
def insertStart (label : X → J) (x : X) :=
  ((D (label x)).triples (M (label x))).map (Prod.mk x)

/-- Joint measure.
Integrate over the starting label after forming the triples. -/
def joint (label : X → J) (μ : Measure X) : Measure (X × X × X × ℝ) :=
  μ.bind (insertStart D M label)

/-- One fixed measure.
Prove measurability of the insertion by evaluation on sets. -/
theorem fixed_start {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] :
    Measurable (fun x : X => μ.map (Prod.mk x)) := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  have he (x : X) : μ.map (Prod.mk x) E = μ (Prod.mk x ⁻¹' E) :=
    Measure.map_apply (show Measurable (Prod.mk x : Y → X × Y) by fun_prop) hE
  simp_rw [he]
  exact measurable_measure_prodMk_left hE

variable [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Countably many measures.
Use measurability of the label map. -/
theorem varying_start {Y : Type} [MeasurableSpace Y] (μ : J → Measure Y)
    (hf : ∀ j, IsFiniteMeasure (μ j)) (h : Measurable label) :
    Measurable (fun x => (μ (label x)).map (Prod.mk x)) := by
  let f : X × J → Measure (X × Y) := fun p => (μ p.2).map (Prod.mk p.1)
  have hg : Measurable f := by
    apply measurable_from_prod_countable_left
    intro j
    have := hf j
    exact fixed_start (μ j)
  exact hg.comp (measurable_id.prodMk h)

variable [IsFiniteMeasure ν] [∀ j, Countable (ι j)]

/-- Measurability of the inserted family.
Use finiteness of each measure on triples. -/
theorem insert_measurable (h : Measurable label) : Measurable (insertStart D M label) := by
  apply varying_start (fun j => (D j).triples (M j)) _ h
  intro j
  exact ⟨by rw [(D j).triples_mass]; exact ENNReal.one_lt_top⟩

/-- First projection.
Recover the initial measure. -/
theorem joint_fst (h : Measurable label) (μ : Measure X) :
    (joint D M label μ).map Prod.fst = μ := by
  rw [joint,Measure.map_bind (insert_measurable D M h).aemeasurable measurable_fst.aemeasurable]
  have he (x : X) : (insertStart D M label x).map Prod.fst = Measure.dirac x := by
    rw [insertStart,Measure.map_map measurable_fst (show Measurable (Prod.mk x : X × X × ℝ → X × X × X × ℝ) by fun_prop)]
    simp only [Function.comp_def,Measure.map_const,(D (label x)).triples_mass,one_smul]
  simp_rw [he]
  exact Measure.bind_dirac

/-- Projection to the triples.
Remove the inserted label before integration. -/
theorem joint_snd (h : Measurable label) (μ : Measure X) :
    (joint D M label μ).map Prod.snd =
      μ.bind (fun x => (D (label x)).triples (M (label x))) := by
  rw [joint,Measure.map_bind (insert_measurable D M h).aemeasurable measurable_snd.aemeasurable]
  have he (x : X) : (insertStart D M label x).map Prod.snd =
      (D (label x)).triples (M (label x)) := by
    rw [insertStart,Measure.map_map measurable_snd (show Measurable (Prod.mk x : X × X × ℝ → X × X × X × ℝ) by fun_prop)]
    exact Measure.map_id
  simp_rw [he]

end Flows.Anosov.Records

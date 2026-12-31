import Flows.Billiards3D.Towers.JoinFirst
import Mathlib.MeasureTheory.Measure.Continuity

/-! # Invariance of an induced map on a measurable set -/

open Set MeasureTheory Filter
noncomputable section
namespace Flows.Billiards3D.Section.Visit

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → X} {E D : Set X}

/-- The first visit is in the target by the prescribed index. -/
def due (f : X → X) (E D : Set X) (n : ℕ) :=
  {x | 1 ≤ first f E x ∧ first f E x ≤ n ∧ induced f E x ∈ D}

omit [MeasurableSpace X] in
/-- Due mono. -/
theorem due_mono (f : X → X) (E D : Set X) : Monotone (due f E D) :=
  fun _ _ hij _ hx => ⟨hx.1,hx.2.1.trans hij,hx.2.2⟩

/-- Due meas. -/
theorem due_meas (hf : Measurable f) (he : MeasurableSet E) (hd : MeasurableSet D) (n : ℕ) :
    MeasurableSet (due f E D n) := by
  have hm := measurable_first hf he
  exact (hm (Set.to_countable (Ici 1)).measurableSet).inter
    ((hm (Set.to_countable (Iic n)).measurableSet).inter (measurable_induced hf he hd))

omit [MeasurableSpace X] in
/-- One step before the visit. -/
theorem due_step (f : X → X) (E D : Set X) (n : ℕ) :
    due f E D (n+1) ⊆ f ⁻¹' ((D ∩ E) ∪ (due f E D n \ E)) := by
  intro x hx
  obtain ⟨hp,hq,hr⟩ := hx
  unfold induced at hr
  generalize hm : first f E x = m at hp hq hr
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨ht,hu⟩ := (first_eq hp).mp hm
  rw [Function.iterate_succ_apply] at ht hr
  by_cases hm' : m = 0
  · subst m; exact Or.inl ⟨hr,ht⟩
  have he : first f E (f x) = m := by
    refine (first_eq (by omega)).mpr ⟨ht,fun i hi hj => ?_⟩
    rw [← Function.iterate_succ_apply]
    exact hu _ (by omega) (by omega)
  refine Or.inr ⟨⟨by omega,by omega,by rwa [induced,he]⟩,?_⟩
  exact hu 1 le_rfl (by omega)

/-- Subinvariance for the finite visit sets.
The terms outside the base are nested and can be cancelled by finiteness. -/
theorem due_bound [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    (he : MeasurableSet E) (hd : MeasurableSet D) (n : ℕ) :
    μ (due f E D n ∩ E) ≤ μ (D ∩ E) := by
  have h := (due_mono f E D) (Nat.le_succ n)
  refine ENNReal.le_of_add_le_add_right (measure_ne_top μ (due f E D n \ E)) ?_
  rw [measure_inter_add_sdiff _ he]
  have hm := (hd.inter he).union ((due_meas hf.measurable he hd n).diff he)
  exact (measure_mono (Subset.trans h (due_step f E D n))).trans
    ((hf.measure_preimage hm.nullMeasurableSet).trans_le (measure_union_le _ _))

/-- The first return preserves the restricted measure. -/
theorem preserves [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    (he : MeasurableSet E) : MeasurePreserving (induced f E) (μ.restrict E) (μ.restrict E) := by
  have hm := measurable_induced hf.measurable he
  refine ⟨hm,Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.mpr ?_)
    (by rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ])⟩
  intro D hd
  rw [Measure.map_apply hm hd,Measure.restrict_apply (hm hd),Measure.restrict_apply hd]
  let V := fun n => due f E D n ∩ E
  have hv : Monotone V :=
    fun _ _ hij => inter_subset_inter (((due_mono f E D) hij)) subset_rfl
  refine le_trans (measure_mono_ae (t := ⋃ n, V n) ?_) ?_
  · filter_upwards [first_positive hf he] with x hx h
    exact mem_iUnion.mpr ⟨first f E x,⟨hx h.2,le_rfl,h.1⟩,h.2⟩
  rw [hv.measure_iUnion]
  exact iSup_le (due_bound hf he hd)

end Flows.Billiards3D.Section.Visit

module

public import Flows.Anosov.Records.RecordsFirst

/-! # Measurable labels of a preceding record -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Records.ArcPartitions
variable {I Q : ArcCell} {l : ℝ} {f : ℕ → ℝ → ℝ} (P : ArcPartitions I f l)
    {h : ℕ → ℝ → ℝ} {s : ℕ → ArcCell → ℝ} {d x : ℝ} {m n : ℕ} {Z : Set ℝ}

/-- Assigned set.
Restrict to labels with the specified preceding cell. -/
def earlier (h : ℕ → ℝ → ℝ) (s : ℕ → ArcCell → ℝ) (d : ℝ) (Z : Set ℝ)
    (m : ℕ) (Q : ArcCell) : Set ℝ :=
  Z ∩ Q.labels ∩ {x | ∃ n, P.Precedes h s d m n x}

/-- First crossing event.
Use finitely many earlier times. -/
theorem first_measurable (n : ℕ) : MeasurableSet {x | P.First h s d n x} := by
  have e : {x | P.First h s d n x} =
      {x | P.Below h s d n x} ∩ ⋂ i < n, {x | P.Below h s d i x}ᶜ := by
    ext x
    simp [First]
  rw [e]
  exact (P.below_measurable n).inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => (P.below_measurable i).compl)

/-- Predecessor event.
Require the absence of intermediate records. -/
theorem precedes_measurable (m n : ℕ) : MeasurableSet {x | P.Precedes h s d m n x} := by
  have e : {x | ∀ i, m < i → i < n → ¬ Record h i (P.cell i x)} =
      ⋂ i, ⋂ (_ : m < i), ⋂ (_ : i < n), {x | Record h i (P.cell i x)}ᶜ := by
    ext x
    simp
  change MeasurableSet ({x | P.First h s d n x} ∩ ({_x : ℝ | m < n} ∩
    ({x | Record h m (P.cell m x)} ∩ {x | ∀ i, m < i → i < n → ¬ Record h i (P.cell i x)})))
  rw [e]
  exact (P.first_measurable n).inter ((MeasurableSet.const _).inter
    ((P.measurable_record h m).inter (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        (P.measurable_record h i).compl)))

/-- Measurability of the assigned set.
Take the countable union over stopping times. -/
theorem earlier_measurable (hz : MeasurableSet Z) :
    MeasurableSet (P.earlier h s d Z m Q) := by
  unfold earlier
  rw [show {x | ∃ n, P.Precedes h s d m n x} = ⋃ n, {x | P.Precedes h s d m n x} by
    ext x; simp]
  exact (hz.inter measurableSet_Ico).inter (MeasurableSet.iUnion (P.precedes_measurable m))

/-- Total stopping convention.
Assign time zero when no crossing occurs. -/
theorem exists_cut (h : ℕ → ℝ → ℝ) (s : ℕ → ArcCell → ℝ) (d x : ℝ) :
    ∃ n, P.Below h s d n x ∨ (n = 0 ∧ ¬ ∃ i, P.Below h s d i x) := by
  by_cases he : ∃ n, P.Below h s d n x
  · exact ⟨_,Or.inl he.choose_spec⟩
  exact ⟨0,Or.inr ⟨rfl,he⟩⟩

open Classical in
/-- Stopping scale.
Read the scale at the least assigned time. -/
def cutScale (h : ℕ → ℝ → ℝ) (s : ℕ → ArcCell → ℝ) (d x : ℝ) :=
  let n := Nat.find (P.exists_cut h s d x)
  s n ((P.atBlock n).containing x)

/-- Measurability of the scale.
Use measurable selection of the least index. -/
theorem cutScale_measurable : Measurable (P.cutScale h s d) := by
  classical
  apply Measurable.find (f := fun n x => s n ((P.atBlock n).containing x))
    (p := fun n x => P.Below h s d n x ∨ (n = 0 ∧ ¬ ∃ i, P.Below h s d i x))
    _ _ (P.exists_cut h s d)
  · intro n E _
    exact (P.atBlock n).measurable_cases fun Q => s n Q ∈ E
  intro n
  have H : MeasurableSet {x | ¬ ∃ i, P.Below h s d i x} := by
    rw [show {x | ¬ ∃ i, P.Below h s d i x} = (⋃ i, {x | P.Below h s d i x})ᶜ by
      ext x; simp]
    exact (MeasurableSet.iUnion P.below_measurable).compl
  exact (P.below_measurable n).union ((MeasurableSet.const _).inter H)

/-- Value at a crossing.
Recover the true stopping scale on the crossing set. -/
theorem First.scale {P : ArcPartitions I f l} (hx : P.First h s d n x) :
    P.cutScale h s d x = s n ((P.atBlock n).containing x) := by
  classical
  have H : Nat.find (P.exists_cut h s d x) = n := by
    refine le_antisymm (Nat.find_min' _ (Or.inl hx.1)) (le_of_not_gt fun ht => ?_)
    exact hx.2 _ ht ((Nat.find_spec (P.exists_cut h s d x)).resolve_right
      fun h' => h'.2 ⟨n,hx.1⟩)
  unfold cutScale
  rw [H]

end Flows.Anosov.Records.ArcPartitions

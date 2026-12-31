import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exceptional sets for finite families with bounded multiplicity -/

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {I : Finset ι} {Q : ι → Set X} {B : Set X} {ε M : ℝ}

/-- Multiplicity is counted with repetitions of the same set. -/
def BoundedOverlap (I : Finset ι) (Q : ι → Set X) (M : ℝ) : Prop :=
  ∀ x, (∑ i ∈ I, (Q i).indicator (fun _ => (1:ℝ)) x) ≤ M

/-- Select the sets with a prescribed proportion of rejections. -/
def exceptional (μ : Measure X) (I : Finset ι) (Q : ι → Set X) (B : Set X) (ε : ℝ) : Set X :=
  ⋃ i ∈ I.filter (fun i => ε * μ.real (Q i) ≤ μ.real (Q i ∩ B)), Q i

omit [IsFiniteMeasure μ] in
theorem mem_exceptional {x : X} :
    x ∈ exceptional μ I Q B ε ↔
      ∃ i ∈ I, ε * μ.real (Q i) ≤ μ.real (Q i ∩ B) ∧ x ∈ Q i := by
  simp only [exceptional,mem_iUnion,Finset.mem_filter]
  grind

omit [IsFiniteMeasure μ] in
theorem measurable_exceptional (hQ : ∀ i ∈ I, MeasurableSet (Q i)) :
    MeasurableSet (exceptional μ I Q B ε) :=
  (Finset.finite_toSet _).measurableSet_biUnion (fun i hi => hQ i (Finset.mem_filter.mp hi).1)

/-- Only rejected points in the selected union enter this bound. -/
theorem exceptional_inter (hQ : ∀ i ∈ I, MeasurableSet (Q i))
    (hM : BoundedOverlap I Q M) (hB : MeasurableSet B) (he : 0 < ε) :
    μ.real (exceptional μ I Q B ε) ≤
      (M / ε) * μ.real (exceptional μ I Q B ε ∩ B) := by
  let S := I.filter (fun i => ε * μ.real (Q i) ≤ μ.real (Q i ∩ B))
  let U := exceptional μ I Q B ε
  have hi (i) (h : i ∈ S) := (hQ i (Finset.mem_filter.mp h).1).inter hB
  have hu : MeasurableSet (U ∩ B) := (measurable_exceptional hQ).inter hB
  let f := fun i => (Q i ∩ B).indicator (fun _ => (1:ℝ))
  have hfi (i) (h : i ∈ S) : Integrable (f i) μ := (integrable_const _).indicator (hi i h)
  have hp : (fun x => ∑ i ∈ S, f i x) ≤ (U ∩ B).indicator (fun _ => M) := by
    intro x
    by_cases hx : x ∈ U ∩ B
    · rw [indicator_of_mem hx]
      have hh : (∑ i ∈ S, f i x) ≤ ∑ i ∈ I, (Q i).indicator (fun _ => (1:ℝ)) x := by
        refine le_trans (Finset.sum_le_sum (g := fun i => (Q i).indicator (fun _ => (1:ℝ)) x)
          (fun i _ => ?_)) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => indicator_nonneg (fun _ _ => zero_le_one) _))
        by_cases h : x ∈ Q i
        · simp [f,h,hx.2]
        · simp [f,h]
      exact hh.trans (hM x)
    rw [indicator_of_notMem hx]
    exact le_of_eq (Finset.sum_eq_zero fun i h => indicator_of_notMem
      (fun hi' : x ∈ Q i ∩ B => hx ⟨mem_iUnion₂.mpr ⟨i,h,hi'.1⟩,hi'.2⟩) _)
  have ht := integral_mono (integrable_finsetSum S hfi) ((integrable_const _).indicator hu) hp
  rw [integral_finsetSum S hfi,integral_indicator_const M hu,smul_eq_mul] at ht
  have hsum : ε * μ.real U ≤ μ.real (U ∩ B) * M := by
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le S Q) he.le) ?_
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum ?_) ht
    intro i h
    unfold f
    rw [integral_indicator_const 1 (hi i h),smul_eq_mul,mul_one]
    exact (Finset.mem_filter.mp h).2
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ he).mpr (by rw [mul_comm _ ε,mul_comm M]; exact hsum)
end Flows.Billiards3D.Section.Polygon
end

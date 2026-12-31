module

public import Flows.Anosov.Records.RecordsPartition

/-! # Integrating a pointwise sum -/

@[expose] public section
open MeasureTheory Set Real Filter
open scoped ENNReal Function
noncomputable section
namespace Flows.Anosov.Records
variable {X J : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {Q : J → Set X} {P : Set X} {r : J → ℝ} {B : ℝ}

/-- Record sum.
Bound each finite partial sum before passing to the full series. -/
theorem record_cost (hp : MeasurableSet P) (hm : ∀ j, MeasurableSet (Q j))
    (hs : ∀ j, Q j ⊆ P) (hr : ∀ j, 0 ≤ r j)
    (hb : ∀ S : Finset J, ∀ x ∈ P, (∀ j ∈ S, x ∈ Q j) → ∑ j ∈ S, r j ≤ B) :
    Summable (fun j => ν.real (Q j) * r j) ∧
    (∑' j, ν.real (Q j) * r j) ≤ ν.real P * B := by
  classical
  have hh (S : Finset J) : (∑ j ∈ S, ν.real (Q j) * r j) ≤ ν.real P * B := by
    let g (j : J) := (Q j).indicator fun _ => r j
    have hi (j) : Integrable (g j) ν := (integrable_const _).indicator (hm j)
    have hu (x) : ∑ j ∈ S, g j x ≤ P.indicator (fun _ => B) x := by
      by_cases hx : x ∈ P
      · rw [indicator_of_mem hx]
        have h := hb (S.filter fun j => x ∈ Q j) x hx fun j hj => (Finset.mem_filter.mp hj).2
        simpa only [Finset.sum_filter,g,indicator_apply] using h
      rw [indicator_of_notMem hx]
      exact le_of_eq (Finset.sum_eq_zero fun j _ => indicator_of_notMem
        (fun h => hx (hs j h)) _)
    have he := integral_mono (integrable_finsetSum S fun j _ => hi j)
      ((integrable_const _).indicator hp) hu
    rw [integral_finsetSum S fun j _ => hi j,integral_indicator hp,
      setIntegral_const,smul_eq_mul] at he
    refine le_trans (le_of_eq ?_) he
    apply Finset.sum_congr rfl
    intro j _
    unfold g
    rw [integral_indicator (hm j),setIntegral_const,smul_eq_mul]
  have ht := summable_of_sum_le (fun j => mul_nonneg measureReal_nonneg (hr j)) hh
  exact ⟨ht,le_of_tendsto ht.hasSum (Eventually.of_forall hh)⟩

end Flows.Anosov.Records

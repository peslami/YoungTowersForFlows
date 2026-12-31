module

public import Flows.Anosov.Records.RecordsOrigin

/-! # Summation at a destination -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Flows.Anosov.Records
variable {X J : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {Q : J → Set X} {w : X → ℝ} {E : Set X} {b : J → ℝ} {B : ℝ}

/-- Destination sum.
Integrate the overlap estimate over a measurable destination set. -/
theorem destination_sum (hw : Integrable w ν)
    (hm : ∀ j, MeasurableSet (Q j)) (hb : ∀ j, 0 ≤ b j)
    (hu : ∀ᵐ x ∂ν, ∀ S : Finset J, (∀ j ∈ S, x ∈ Q j) → ∑ j ∈ S, b j ≤ B * w x) :
    Summable (fun j => b j * ν.real (Q j ∩ E)) ∧
    ∑' j, b j * ν.real (Q j ∩ E) ≤ B * ∫ x in E, w x ∂ν := by
  classical
  have hh (S : Finset J) : ∑ j ∈ S, b j * ν.real (Q j ∩ E) ≤ B * ∫ x in E, w x ∂ν := by
    let g (j : J) := (Q j).indicator fun _ => b j
    have hi (j) : Integrable (g j) (ν.restrict E) :=
      (integrable_const _).indicator (hm j)
    have h : ∀ᵐ x ∂ν.restrict E, ∑ j ∈ S, g j x ≤ B * w x := by
      filter_upwards [ae_restrict_of_ae hu] with x hux
      have hh' := hux (S.filter fun j => x ∈ Q j) fun j hj => (Finset.mem_filter.mp hj).2
      simpa only [Finset.sum_filter,g,indicator_apply] using hh'
    have hh' := integral_mono_ae (integrable_finsetSum S fun j _ => hi j)
      (hw.integrableOn.const_mul B) h
    rw [integral_finsetSum S fun j _ => hi j,integral_const_mul] at hh'
    refine le_trans (le_of_eq ?_) hh'
    apply Finset.sum_congr rfl
    intro j _
    unfold g
    rw [integral_indicator (hm j),setIntegral_const,smul_eq_mul,
      Measure.real,Measure.real,Measure.restrict_apply (hm j),mul_comm]
  have ht := summable_of_sum_le (fun j => mul_nonneg (hb j) measureReal_nonneg) hh
  exact ⟨ht,le_of_tendsto ht.hasSum (Eventually.of_forall hh)⟩

end Flows.Anosov.Records

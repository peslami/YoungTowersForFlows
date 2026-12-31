import Flows.Billiards3D.Towers.JoinFirst
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Occupation between successive returns to a measurable section -/

open Set MeasureTheory Filter
open scoped ENNReal Classical Topology
noncomputable section
namespace Flows.Billiards3D.Section.Visit

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → X} {E : Set X} {g : X → ℝ≥0∞}

/-- No visit among the first n indices starting at zero. -/
def avoids (f : X → X) (E : Set X) (n : ℕ) := {x | ∀ j < n, f^[j] x ∉ E}

/-- Integrand for a single visit index. -/
def contribution (f : X → X) (E : Set X) (g : X → ℝ≥0∞) (n : ℕ) :=
  (f ⁻¹' avoids f E n).indicator (g ∘ f^[n])

/-- Measurable avoidance sets. -/
theorem avoids_meas (hf : Measurable f) (he : MeasurableSet E) (n : ℕ) :
    MeasurableSet (avoids f E n) := by
  simp only [avoids,ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ((hf.iterate j) he).compl

/-- Measurable contributions. -/
theorem contribution_meas (hf : Measurable f) (he : MeasurableSet E) (hg : Measurable g) (n : ℕ) :
    Measurable (contribution f E g n) :=
  (hg.comp (hf.iterate n)).indicator (hf (avoids_meas hf he n))

omit [MeasurableSpace X] in
/-- The index zero always contributes. -/
theorem zero_contribution (f : X → X) (E : Set X) (g : X → ℝ≥0∞) :
    contribution f E g 0 = g := by
  funext x
  rw [contribution,indicator_of_mem (show x ∈ f ⁻¹' avoids f E 0 from
    fun j hj => (Nat.not_lt_zero j hj).elim)]
  rfl

omit [MeasurableSpace X] in
/-- Removing the initial index. -/
theorem next_contribution (f : X → X) (E : Set X) (g : X → ℝ≥0∞) (n : ℕ) :
    contribution f E g (n+1) = Eᶜ.indicator (contribution f E g n) ∘ f := by
  funext x
  have he : x ∈ f ⁻¹' avoids f E (n+1) ↔ f x ∉ E ∧ f x ∈ f ⁻¹' avoids f E n := by
    constructor
    · intro h
      exact ⟨h 0 (by omega),fun j hj => h (j+1) (by omega)⟩
    rintro ⟨h,h'⟩ (_|j) hj
    · exact h
    exact h' j (by omega)
  simp only [contribution,Function.comp_apply,Set.indicator,mem_compl_iff,he,
    Function.iterate_succ_apply]
  split_ifs <;> first | rfl | tauto

/-- Exact cancellation at any finite cutoff. -/
theorem partial_occupation (hf : MeasurePreserving f μ μ) (he : MeasurableSet E)
    (hg : Measurable g) (n : ℕ) :
    (∑ j ∈ Finset.range n, ∫⁻ x in E, contribution f E g j x ∂μ) +
      (∫⁻ x, contribution f E g n x ∂μ) = ∫⁻ x, g x ∂μ := by
  induction n with
  | zero => simp [zero_contribution]
  | succ n ih =>
    rw [Finset.sum_range_succ,add_assoc,next_contribution]
    have hm := (contribution_meas hf.measurable he hg n).indicator he.compl
    have hh := lintegral_map hm hf.measurable (μ := μ)
    rw [hf.map_eq,lintegral_indicator he.compl] at hh
    rw [← ih,← lintegral_add_compl (μ := μ) (contribution f E g n) he]
    rw [hh]
    rfl

end Flows.Billiards3D.Section.Visit

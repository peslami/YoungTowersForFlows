module

public import ErgodicTheory.Inducing.ReturnLevels
public import ErgodicTheory.Suspension.LongerReturns
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Kac's integral identity

The return time is a measurable representative on the entire section.
Its first-return property is used only almost everywhere on the
rectangle. The level decomposition justifies summation for signed
integrable observables, including unbounded roofs.
-/

@[expose] public section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
namespace Flows.Framework.Inducing
variable {S : Type*} {f : S → S} {R B : Set S} {n : S → ℕ}
open Tower
variable [MeasurableSpace S] {μ : Measure S} {g : S → ℝ}

/-- First-return hypotheses. Almost every orbit
meets the rectangle, and almost every departure there returns at the
specified first positive time. -/
structure FirstReturn (f : S → S) (R : Set S) (n : S → ℕ) (μ : Measure S) : Prop where
  preserves : MeasurePreserving f μ μ
  rectangle : MeasurableSet R
  index : Measurable n
  hit : ∀ᵐ x ∂μ, ∃ j : ℕ, f^[j] x ∈ R
  first : ∀ᵐ x ∂μ.restrict R, IsLeast {j : ℕ | 0 < j ∧ f^[j] x ∈ R} (n x)

/-- Contribution of a level. Retain the value at
the indicated iterate only when the first return is later. -/
noncomputable def term (f : S → S) (R : Set S) (g : S → ℝ) (j : ℕ) : S → ℝ :=
  (delay f R j).indicator (fun x => g (f^[j] x))

omit [MeasurableSpace S] in
/-- Finite support on each returning orbit. The
zeroth term is included and the return point itself is excluded. -/
theorem term_sum {x : S} {m : ℕ} (h : IsLeast {j : ℕ | 0 < j ∧ f^[j] x ∈ R} m)
    (g : S → ℝ) :
    (∑' j, term f R g j x) = elapsed f g m x := by
  have hd (j : ℕ) : x ∈ delay f R j ↔ j < m := by
    constructor
    · intro hj
      by_contra! hn
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.1.ne'
      exact hj k hn h.1.2
    · intro hj k hk he
      exact (hj.not_ge ((h.2 ⟨Nat.succ_pos k,he⟩).trans hk))
  rw [tsum_eq_sum (s := Finset.range m),elapsed_eq]
  · exact Finset.sum_congr rfl fun j hj => indicator_of_mem ((hd j).mpr (Finset.mem_range.mp hj)) _
  · exact fun j hj => indicator_of_notMem (mt (hd j).mp (mt Finset.mem_range.mpr hj)) _

namespace FirstReturn
variable (h : FirstReturn f R n μ)
include h

/-- Measurable contributions. Use the measurable
delay set and the fixed iterate. -/
theorem measurable_term (hg : Measurable g) (j : ℕ) : Measurable (term f R g j) :=
  (hg.comp (h.preserves.measurable.iterate j)).indicator
    (delay_measurable h.preserves.measurable h.rectangle j)

variable [IsFiniteMeasure μ]

/-- Sum of absolute integrals. The level measures
recover the entire section measure, with no return-time factor left. -/
theorem absolute (hg : Measurable g) :
    (∑' j, ∫⁻ x in R, ‖term f R g j x‖ₑ ∂μ) = ∫⁻ x, ‖g x‖ₑ ∂μ := by
  calc
    _ = ∑' j, ∫⁻ x, ‖g x‖ₑ ∂level μ f R j := by
      refine tsum_congr fun j => ?_
      rw [level,lintegral_map hg.eNorm (h.preserves.measurable.iterate j),
        ← lintegral_indicator (delay_measurable h.preserves.measurable h.rectangle j)]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ delay f R j <;> simp [term,hx]
    _ = _ := by rw [← lintegral_sum_measure,sum_levels h.preserves h.rectangle h.hit]

/-- Integrable return sum. The sum of the absolute
values bounds the norm of the signed sum. -/
theorem integrable (hg : Measurable g) (hi : Integrable g μ) :
    Integrable (fun x => elapsed f g (n x) x) (μ.restrict R) := by
  have hm : Measurable fun p : ℕ × S => elapsed f g p.1 p.2 :=
    measurable_from_prod_countable_right (measurable_elapsed h.preserves.measurable hg)
  refine ⟨(hm.comp (h.index.prodMk measurable_id)).aestronglyMeasurable,?_⟩
  have ha (j : ℕ) := (h.measurable_term hg j).eNorm
  have hb := lintegral_tsum (μ := μ.restrict R)
    (f := fun j x => ‖term f R g j x‖ₑ) (fun j => (ha j).aemeasurable)
  rw [h.absolute hg] at hb
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hb.trans_lt hi.hasFiniteIntegral)
  filter_upwards [h.first] with x hx
  rw [← term_sum hx g]
  exact eNorm_tsum_le_tsum_eNorm

/-- Kac's formula. Integrate the complete sum over
the unnormalized restriction to the rectangle. -/
theorem kac (hg : Measurable g) (hi : Integrable g μ) :
    (∫ x in R, elapsed f g (n x) x ∂μ) = ∫ x, g x ∂μ := by
  have hs : Integrable g (Measure.sum (level μ f R)) := by
    rwa [sum_levels h.preserves h.rectangle h.hit]
  calc
    _ = ∫ x in R, ∑' j, term f R g j x ∂μ :=
      integral_congr_ae (h.first.mono fun x hx => (term_sum hx g).symm)
    _ = ∑' j, ∫ x in R, term f R g j x ∂μ :=
      integral_tsum (fun j => (h.measurable_term hg j).aestronglyMeasurable)
        (by rw [h.absolute hg]; exact hi.hasFiniteIntegral.ne)
    _ = ∑' j, ∫ x, g x ∂level μ f R j := by
      refine tsum_congr fun j => ?_
      rw [term,integral_indicator (delay_measurable h.preserves.measurable h.rectangle j),
        level,integral_map (h.preserves.measurable.iterate j).aemeasurable hg.aestronglyMeasurable]
    _ = _ := by rw [← integral_sum_measure hs,sum_levels h.preserves h.rectangle h.hit]

end FirstReturn
end Flows.Framework.Inducing

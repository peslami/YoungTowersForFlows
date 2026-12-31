module

public import Flows.Framework.Criteria.StripSizeTail

/-! # The strip-size criterion in terms of infima -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace Flows.Framework.YoungStructure
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {width : List ι → ℝ} {b c : ℝ}

/-- For Proposition 4.3. Expansion per unit time.
The infimum is taken on the original departure strip.
The positive lower bound on the clock ensures boundedness below. -/
theorem strip_size_infimum (ht : T.ExponentialTail) (hc : 0 < c) (hb : 0 < b)
    (hw : ∀ i, c * Real.exp (-b * sInf (T.B.timeS '' T.A i)) ≤ width [i]) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      T.ν (⋃ i, ⋃ (_ : width [i] < s), T.A i) ≤ ENNReal.ofReal (C*s^κ) := by
  apply strip_size_tail ht hc hb
  intro i x hx
  have hl : BddBelow (T.B.timeS '' T.A i) := by
    refine ⟨T.c,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact T.lower z (mem_iUnion.mpr ⟨i,hz⟩)
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (csInf_le hl (mem_image_of_mem _ hx))
      (neg_nonpos.mpr hb.le))) hc.le).trans (hw i)

end Flows.Framework.YoungStructure

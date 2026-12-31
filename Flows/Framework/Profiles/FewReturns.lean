module

public import Flows.Framework.Profiles.ForwardMoment

/-! # The measure of futures with few completed returns -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)
open scoped ENNReal
noncomputable section

/-- Count threshold. Invariance keeps every
departure in the domain outside one null set, independently of time. -/
theorem count_threshold :
    ∀ᵐ x ∂T.ν, ∀ t : ℝ, 0 ≤ t → ∀ n : ℕ,
      T.partialMap.count x t < n ↔ t < elapsed T.F T.B.timeS n x := by
  have hv : ∀ᵐ x ∂T.ν, ∀ j : ℕ, T.F^[j] x ∈ ⋃ i, T.A i :=
    ae_all_iff.mpr fun j => (T.strips.invariant.iterate j).quasiMeasurePreserving.ae T.strips.cover
  filter_upwards [hv] with x hx
  intro t ht n
  rw [← not_le,T.partialMap.le_count x ht, PartialReturn.completed,
    and_iff_right (show T.partialMap.valid x n from fun j _ => hx j)]
  exact not_le

include V in
/-- Few returns. Apply the forward moment bound
at a fixed positive exponent to the strict threshold event. -/
theorem few_returns (ht : T.ExponentialTail) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ n : ℕ,
      T.ν {x | T.partialMap.count x t < n} ≤ ENNReal.ofReal (Real.exp (C*a*n-a*t)) := by
  obtain ⟨a,C,ha,hC,h⟩ := V.stable_moments ht
  refine ⟨a,C,ha,hC,fun t ht n => ?_⟩
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (a * elapsed T.F T.B.timeS n x))) :=
    (measurable_const.mul (measurable_elapsed T.strips.invariant.measurable T.timeS n)).exp.ennreal_ofReal
  rw [Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  refine le_trans ?_ (ENNReal.div_le_div_right (V.forward_moment (h a ha.le le_rfl n)) _)
  refine le_trans (measure_mono_ae ?_) (meas_ge_le_lintegral_div hm.aemeasurable
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top)
  filter_upwards [count_threshold (T := T)] with x hx
  intro he
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((hx t ht n).mp he).le ha.le))

end
end Realization
end YoungStructure
end Flows.Framework

import Flows.Billiards3D.Towers.JoinTail
import Flows.Billiards3D.Visits.VisitFrequency
import Flows.Billiards3D.Exchange.Back
import Flows.Billiards3D.Exchange.Exchange
import Flows.Billiards3D.Exchange.Metric

/-! # Count the section points with no visit after the initial one -/

open Set Real Billiard3D MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Block
open Motion

variable {T : Table} {hT : T.FiniteHorizon} (A : Block (periodic hT)) {a c K : ℝ}

/-- Omission of the first n visits.
The index starts at zero. Precomposition by the next section map moves it to one. -/
def misses (n : ℕ) := {x | ∀ j < n, (nextPoint hT)^[j] x ∉ A.Q}

/-- Misses meas. -/
theorem misses_meas (n : ℕ) : MeasurableSet (A.misses n) := by
  simp only [misses,ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (((nextPoint_meas hT).iterate j) A.measurable).compl

/-- Section iterate. -/
theorem section_iterate (w : Orbit T) (j : ℕ) :
    (nextPoint hT)^[j] (w.point (periodic hT) 0) = w.point (periodic hT) j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply',ih,(return_orbit hT w _).1,Nat.cast_succ]

/-- No visit implies a short count in Q4. -/
theorem misses_flat (h₄ : A.Q4 a c K) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    flat (periodic hT) (A.misses n) ≤ ENNReal.ofReal (K * exp (-c*n)) := by
  have hf : Measurable (T.flow (offset T)) :=
    (flow_meas T).comp (measurable_const.prodMk measurable_id)
  have hg : Measurable (T.Fb (offset T)) := hf.comp Table.measurable_F
  have hi : Measurable (A.Q.indicator (fun _ => (1:ℝ))) := measurable_const.indicator A.measurable
  refine le_trans ?_ (h₄ n hn)
  rw [flat,Table.muFlat,Measure.map_map (periodic hT).borel hf,
    Measure.map_apply ((periodic hT).borel.comp hf) (A.misses_meas n),Measure.map_apply hf]
  · apply measure_mono_ae
    filter_upwards [ae_orbit hT] with x hx h
    obtain ⟨w,rfl⟩ := hx
    change w.point (periodic hT) 0 ∈ A.misses n at h
    change (∑ i ∈ Finset.range n, A.Q.indicator (fun _ => (1:ℝ))
      ((periodic hT).project ((T.Fb (offset T))^[i] (w.atSection 0)))) < a*n
    rw [Finset.sum_eq_zero]
    · exact mul_pos ha (Nat.cast_pos.mpr hn)
    intro i hi'
    rw [w.shifted_iterate hT,zero_add]
    have he := h i (Finset.mem_range.mp hi')
    rw [section_iterate] at he
    exact indicator_of_notMem he _
  exact measurableSet_lt (Finset.measurable_fun_sum _ fun i _ =>
    hi.comp ((periodic hT).borel.comp (hg.iterate i))) measurable_const

/-- The normalized restriction and the shift by one collision.
Every member of the set on the left has no hit at indices 1 through n. -/
theorem misses_mass (h₄ : A.Q4 a c K) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    A.mass {p | ∀ j < n, (A.orbitAt p).point (periodic hT) ((j:ℤ)+1) ∉ A.Q} ≤
      (flat (periodic hT) A.Q)⁻¹ * ENNReal.ofReal (K * exp (-c*n)) := by
  let E := nextPoint hT ⁻¹' A.misses n
  have he : MeasurableSet E := nextPoint_meas hT (A.misses_meas n)
  refine (measure_mono (t := A.point ⁻¹' E) ?_).trans ?_
  · intro p hp j hj
    rw [← Function.iterate_succ_apply,← A.orbit_point p,section_iterate,Nat.cast_succ]
    exact hp j hj
  rw [← Measure.map_apply A.embedded.measurable he,A.mass_map,smul_apply,smul_eq_mul]
  refine mul_le_mul_of_nonneg_left
    ((Measure.restrict_le_self (μ := flat (periodic hT)) (s := A.Q) E).trans ?_) bot_le
  unfold E
  rw [flat_nextPoint hT (A.misses_meas n)]
  exact A.misses_flat h₄ ha n hn


end Flows.Billiards3D.Section.Block

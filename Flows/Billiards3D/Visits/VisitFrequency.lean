import Flows.Billiards3D.Visits.VisitUpperSection
import Flows.Billiards3D.Visits.VisitCollar
import Flows.Billiards3D.Visits.VisitTest
import Flows.Billiards3D.Exchange.Coded

/-! # VisitFrequency -/

open Billiard3D MeasureTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion Visits
variable {T : Table} {hT : T.FiniteHorizon} {z : Orbit T} {β C lam : ℝ} {n₀ N : ℕ}

/-- The number of visits to the projected set on the
first n returns, including time zero. -/
def number (hT : T.FiniteHorizon) (Q : Set (Phase T)) (n : ℕ) (x : Phase T) :=
  ∑ j ∈ Finset.range n, Q.indicator (fun _ => (1:ℝ)) ((nextPoint hT)^[j] x)

/-- Next orbit. -/
theorem next_orbit (hT : T.FiniteHorizon) (u : Orbit T) (j : ℕ) :
    (nextPoint hT)^[j] (u.point (periodic hT) 0) = u.point (periodic hT) j := by
  simpa only [iterate,Int.natCast_nonneg,ite_true,Int.toNat_natCast] using
    iterate_orbit hT u j

/-- The two visit counts have the same section measure
at every threshold. -/
theorem number_eq (hT : T.FiniteHorizon) {Q : Set (Phase T)} (hq : MeasurableSet Q)
    (n : ℕ) (b : ℝ) :
    T.muFlat (offset T) {z | (∑ i ∈ Finset.range n, Q.indicator (fun _ => (1:ℝ))
        ((periodic hT).project ((T.Fb (offset T))^[i] z))) < b} =
      flat (periodic hT) {x | number hT Q n x < b} := by
  have hf : Measurable (T.flow (offset T)) :=
    (flow_meas T).comp (measurable_const.prodMk measurable_id)
  have hg : Measurable (T.Fb (offset T)) := hf.comp Table.measurable_F
  have hi : Measurable (Q.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hq

  rw [flat,Table.muFlat,Measure.map_apply hf,Measure.map_map (periodic hT).borel hf,
    Measure.map_apply ((periodic hT).borel.comp hf)]
  · apply measure_congr
    filter_upwards [ae_orbit hT] with x hx
    obtain ⟨u,rfl⟩ := hx
    change ((∑ i ∈ Finset.range n, Q.indicator (fun _ => (1:ℝ))
      ((periodic hT).project ((T.Fb (offset T))^[i] (u.atSection 0)))) < b) ↔
      (number hT Q n (u.point (periodic hT) 0) < b)
    simp only [number,next_orbit,u.shifted_iterate hT,zero_add]
    rfl
  · exact measurableSet_lt (Finset.measurable_fun_sum _ fun i _ =>
      hi.comp ((nextPoint_meas hT).iterate i)) measurable_const
  · exact measurableSet_lt (Finset.measurable_fun_sum _ fun i _ =>
      hi.comp ((periodic hT).borel.comp (hg.iterate i))) measurable_const

/-- Every contribution to the test sum is charged either
to an actual visit or to an exceptional index. -/
theorem test_sum (hT : T.FiniteHorizon) {Q : Set (Phase T)} {r : ℝ} (hr : 0 < r)
    (hq : Q.Nonempty) (β : ℝ) (k : ℕ)
    (hs : ∀ v : Orbit T, v.point (periodic hT) 0 ∈ Metric.thickening r Q →
      v.Good β (k+1) → v.point (periodic hT) 0 ∈ Q)
    (u : Orbit T) (n : ℕ) :
    (∑ j ∈ Finset.range n, Visits.test Q r ((nextPoint hT)^[j] (u.point (periodic hT) 0))) ≤
      number hT Q n (u.point (periodic hT) 0) + ((u.badIndices β k n).card:ℝ) := by
  classical
  have hcard : ((u.badIndices β k n).card:ℝ) =
      ∑ j ∈ Finset.range n, if ¬(u.shift j).Good β (k+1) then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [Orbit.badIndices]
  rw [number,hcard,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [next_orbit]
  have he : (u.shift j).point (periodic hT) 0 = u.point (periodic hT) j := by
    simp [Orbit.point,Orbit.atSection,Orbit.shift]
  rw [← he]
  generalize u.shift j = v
  have ht := (test_unit (Q := Q) hr (v.point (periodic hT) 0)).2
  by_cases hv : v.Good β (k+1)
  · rw [ite_eq_right (not_not.mpr hv),add_zero]
    by_cases hx : v.point (periodic hT) 0 ∈ Q
    · rw [indicator_of_mem hx]
      exact ht
    rw [indicator_of_notMem hx]
    exact le_of_not_gt fun h => hx (hs v (test_positive hr hq h) hv)
  rw [ite_eq_left hv]
  exact ht.trans (le_add_of_nonneg_left (indicator_nonneg (fun _ _ => zero_le_one) _))

/-- Combine the two visit bounds with one fixed cutoff.
The proportion is chosen before that cutoff and before the test. -/
theorem frequent (hT : T.FiniteHorizon) (hm : T.Mixing) (hp : PairRates T C lam)
    (hβ : 0 < β) (hb : β < lam/2) {Q : Set (Phase T)} (hq : MeasurableSet Q)
    (hpos : 0 < flat (periodic hT) Q)
    (hd : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ v : Orbit T,
      v.point (periodic hT) 0 ∈ Metric.thickening r Q → v.Good β (k+1) →
      v.point (periodic hT) 0 ∈ Q) :
    ∃ a c D : ℝ, 0 < a ∧ 0 < c ∧ 1 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
      flat (periodic hT) {x | number hT Q n x < a*n} ≤ ENNReal.ofReal (D*exp (-c*n)) := by
  let μ := flat (periodic hT)
  have : IsFiniteMeasure μ := ⟨by unfold μ; rw [flat_one hT]; simp⟩
  have hq' : Q.Nonempty := nonempty_of_measure_ne_zero hpos.ne'
  let a := fraction * μ.real Q / 2
  have hμ : 0 < μ.real Q := ENNReal.toReal_pos hpos.ne' (measure_ne_top μ Q)
  have ha : 0 < a := half_pos (mul_pos fraction_pos hμ)
  obtain ⟨k,c,hc,hc'⟩ := upper_visits hT hm hp hβ hb ha
  obtain ⟨r,hr,h⟩ := hd k
  have hl := test_integral (μ := μ) hq hr
  obtain ⟨D,d,hD,hd',hd''⟩ := lower_visits hT hm (test_lipschitz Q hr).lipschitzOnWith
    (fun x _ => test_unit hr x) (hμ.trans_le hl)

  refine ⟨a,min c d,1+D,ha,lt_min hc hd',(le_add_of_nonneg_right hD.le),?_⟩
  intro n hn
  refine le_trans ?_ ((add_le_add (hc' n hn) (hd'' n)).trans ?_)
  · refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
    filter_upwards [regular_full hT] with x hx hshort
    obtain ⟨u,rfl⟩ := hx
    by_cases he : a*n < ((u.badIndices β k n).card:ℝ)
    · exact Or.inl ⟨u,rfl,he⟩
    right
    have hcnt := test_sum hT hr hq' β k h u n
    have hsum := add_lt_add_of_lt_of_le
      (show number hT Q n (u.point (periodic hT) 0) < a*n from hshort) (le_of_not_gt he)
    exact (hcnt.trans_lt hsum).trans_le (by
      calc
        a*n+a*n = fraction*n*μ.real Q := by unfold a; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hl (mul_nonneg fraction_pos.le (Nat.cast_nonneg _)))
  rw [← ENNReal.ofReal_add (exp_pos _).le (mul_pos hD (exp_pos _)).le,add_mul,one_mul]
  apply ENNReal.ofReal_le_ofReal
  have hw (b : ℝ) (hb : min c d ≤ b) :
      exp (-b*n) ≤ exp (-(min c d)*n) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb) (Nat.cast_nonneg _))
  exact add_le_add (hw c (min_le_left _ _)) (mul_le_mul_of_nonneg_left
    (hw d (min_le_right _ _)) hD.le)

/-- Exponential frequency of visits. Every positive coded cylinder with the admissible
exponent has an exponential lower visit estimate. -/
theorem Coded.q4 (d : Coded (periodic hT) z β n₀ N C lam)
    (hm : T.Mixing) (hβ : 0 < β) (hb : β < lam/2) :
    ∃ a c D : ℝ, 0 < a ∧ 0 < c ∧ 1 ≤ D ∧ d.block.Q4 a c D := by
  have h (k : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ v : Orbit T,
      v.point (periodic hT) 0 ∈ Metric.thickening r d.block.Q → v.Good β (k+1) →
      v.point (periodic hT) 0 ∈ d.block.Q := by
    obtain ⟨r,hr,h⟩ := Orbit.collar hT d.rates d.exponent (periodic hT) z n₀ N k
    exact ⟨r,hr,fun v hv hg => ⟨v,h v hv hg,rfl⟩⟩
  obtain ⟨a,c,D,ha,hc,hD,hf⟩ := frequent hT hm d.rates hβ hb d.block.measurable d.block.positive h
  refine ⟨a,c,D,ha,hc,hD,fun n hn => ?_⟩
  rw [number_eq hT d.block.measurable]
  exact hf n hn

end Flows.Billiards3D.Section

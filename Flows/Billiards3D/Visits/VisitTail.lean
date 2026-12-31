import Flows.Billiards3D.Visits.VisitClock
import Flows.Billiards3D.Rectangles.Spacing
import Flows.Billiards3D.Exchange.Size

/-! # VisitTail -/

open Billiard3D Set MeasureTheory Filter Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion Visits

variable {T : Table} {hT : T.FiniteHorizon} {C lam β : ℝ} {n m k : ℕ}

/-- The total cost of a tail of clearance tests decays
exponentially, uniformly over the finite truncation. -/
theorem strip_cost {K : ℝ} (hK : 0 ≤ K) (hb : 0 < β) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
      (∑ p ∈ grid 1 k N, K * (3*exp (-β*p.2))) ≤ exp (-(β/2)*k) := by
  obtain ⟨l,_,h⟩ := grid_cost (half_pos hb) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hK)
    one_pos 0
  have hl := h 1 le_rfl
  filter_upwards [eventually_ge_atTop l] with k hk N
  have hg : (∑ p ∈ grid 1 k N, 3*K*exp (-(β/2)*p.2)) ≤ 1 := by
    have hs : grid 1 k N ⊆ grid 1 l N := by
      intro p hp
      obtain ⟨⟨ha,hb'⟩,hc⟩ := mem_grid.mp hp
      exact mem_grid.mpr ⟨⟨hk.trans_lt ha,hb'⟩,hc⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
    simpa using hl N
  refine le_trans ?_ (mul_le_of_le_one_right (exp_pos _).le hg)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hh : (k:ℝ) ≤ p.2 := by exact_mod_cast (mem_grid.mp hp).1.1.le
  rw [show K*(3*exp (-β*p.2)) = 3*K*exp (-β*p.2) by ring,
    mul_left_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)

/-- A measurable exceptional set for large scales follows
directly from the clearance estimate and invariance. -/
theorem tail_tests (hT : T.FiniteHorizon) (hp : PairRates T C lam)
    (hβ : 0 < β) (hb : β < lam/2) :
    ∀ᶠ k : ℕ in atTop, ∃ E : Set (Phase T), MeasurableSet E ∧
        flat (periodic hT) E ≤ ENNReal.ofReal (exp (-(β/2)*k)) ∧
        ∀ u : Orbit T, u.point (periodic hT) 0 ∉ E → u.Good β (k+1) := by
  obtain ⟨K,f,h⟩ := Cutoff.clearance hT
  obtain ⟨l,_,hl⟩ := hp.bad_three hβ hb
  let μ := flat (periodic hT)
  let s := fun i : ℕ => 3*exp (-β*i)
  let E (p : Mark) := iterate hT p.1 ⁻¹' toMeasurable μ (Cutoff.small hT (s p.2))
  have he (p : Mark) : MeasurableSet (E p) := by
    have hi : Measurable (iterate hT p.1) := by
      unfold iterate
      split
      · exact (nextPoint_meas hT).iterate _
      exact (previous_meas hT).iterate _
    exact hi (measurableSet_toMeasurable _ _)
  have ht (p : Mark) : μ (E p) ≤ ENNReal.ofReal (K*s p.2) := by
    change flat (periodic hT) (iterate hT p.1 ⁻¹' _) ≤ _
    rw [iterate_flat hT _ _ (measurableSet_toMeasurable _ _),measure_toMeasurable]
    exact h.measure _ (by unfold s; positivity)
  filter_upwards [eventually_ge_atTop l,strip_cost h.positive.le hβ] with k hk hc
  let U (N : ℕ) := ⋃ p ∈ grid 1 k N, E p
  have hm : Monotone U := by
    intro n m hnm x hx
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨⟨ha,hb'⟩,hi⟩ := mem_grid.mp hp
    exact mem_iUnion₂.mpr ⟨p,mem_grid.mpr ⟨⟨ha,hb'.trans hnm⟩,hi⟩,hx⟩

  refine ⟨⋃ N, U N,MeasurableSet.iUnion fun _ => MeasurableSet.biUnion
    (Finset.countable_toSet _) (fun p _ => he p),?_,?_⟩
  · refine le_of_tendsto (tendsto_measure_iUnion_atTop hm) (Eventually.of_forall fun N => ?_)
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun p _ => ht p).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg h.positive.le
      (show 0 ≤ s p.2 by unfold s; positivity))]
    exact ENNReal.ofReal_le_ofReal (hc N)
  intro u hu n hn i hi
  by_contra hf
  have hbad := hl n (hk.trans (by omega)) (u.shift i) hf
  have hi' := abs_le.mp hi
  apply hu
  refine mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨(i,n),mem_grid.mpr ?_,?_⟩⟩
  · dsimp
    omega
  change iterate hT i (u.point (periodic hT) 0) ∈ toMeasurable μ (Cutoff.small hT (s n))
  rw [iterate_orbit]
  exact subset_toMeasurable μ _ ⟨u.shift i,u.point_shift _ _,hbad⟩

end Flows.Billiards3D.Section

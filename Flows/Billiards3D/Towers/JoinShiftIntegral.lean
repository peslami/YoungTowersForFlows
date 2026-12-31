import Flows.Billiards3D.Towers.JoinShiftCount
import Flows.Billiards3D.Visits.VisitObserve
import Flows.Billiards3D.Flow.FlowVolume
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The time translation estimate in the periodic model -/

open Set Billiard3D Real MeasureTheory
noncomputable section
namespace Flows.Billiards3D.Section.Flight
open Motion

/-- Integrating the intervals at the collisions.
On each removed interval use the squared oscillation bound four. -/
theorem integral_pulses (a r : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hr : ∀ i, 0 ≤ r i)
    (hf : ∀ t, 0 ≤ f t) (hb : ∀ t, f t ≤ 4)
    (h : ∀ s ∈ Ioo (0:ℝ) 1, (∀ i ≤ N, s ∉ Icc (a i-r i) (a i+r i)) → f s ≤ D) :
    (∫ s in (0:ℝ)..1, f s) ≤ D + ∑ i ∈ Finset.range (N+1), 8*r i := by
  let F := Finset.range (N+1)
  let g := fun i => pulse (a i-r i) (a i+r i) 4
  let b := pulse 0 1 D
  have hi (i) (_ : i ∈ F) : Integrable (g i) := pulse_integrable _ _ _
  have hj : Integrable b := pulse_integrable _ _ _
  have hn (s i) (_ : i ∈ F) : 0 ≤ g i s := pulse_nonneg _ _ (by norm_num) _
  have hc (s) : 0 ≤ b s := pulse_nonneg _ _ (by positivity) _
  have H := hj.add (integrable_finsetSum F hi)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  refine (integral_mono_of_nonneg (ae_of_all _ hf) H.integrableOn ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    change f s ≤ b s + ∑ i ∈ F, g i s
    by_cases ht : ∀ i ≤ N, s ∉ Icc (a i-r i) (a i+r i)
    · have h' : b s = D := indicator_of_mem (mem_Icc.mpr ⟨hs.1.le,hs.2.le⟩) _
      exact (h s hs ht).trans (h'.symm.trans_le (le_add_of_nonneg_right
        (Finset.sum_nonneg (hn s))))
    push Not at ht
    obtain ⟨i,hi',hs'⟩ := ht
    have h' : g i s = 4 := indicator_of_mem hs' _
    exact (hb s).trans (h'.symm.trans_le ((Finset.single_le_sum (hn s)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi'))).trans (le_add_of_nonneg_left (hc s))))
  refine (setIntegral_le_integral H (ae_of_all _ fun s =>
    add_nonneg (hc s) (Finset.sum_nonneg (hn s)))).trans ?_
  have ha (i) : (∫ t, g i t) = 8*r i := by
    unfold g
    rw [pulse_mass (by linarith [hr i])]
    ring
  simp only [Pi.add_apply]
  rw [integral_add hj (integrable_finsetSum F hi),integral_finsetSum F hi]
  simp only [ha,b,pulse_mass zero_le_one,F,sub_zero,one_mul,le_refl]

variable {T : Table} {hT : T.FiniteHorizon} {s v : ℝ} {p : Phase T}

/-- Shifted position. -/
theorem shifted_position (hp : p ∈ domain T) (hs : 0 ≤ s+1) :
    evolve hT s p = project hT (T.flow (s+1) (lift (evolve hT (-1) p))) := by
  have hx : lift (evolve hT (-1) p) ∈ T.Omega := evolve_maps hT (-1) hp
  rw [← evolve_nonneg hT (physical_omega hx) hs,project_lift,evolve_add hT _ _ hp]
  ring_nf

/-- A translation of either sign on the whole flow domain. -/
theorem translation (hT : T.FiniteHorizon) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Phase T → ℝ, Framework.HolderControl g 1 1 →
      ∀ v : ℝ, |v| ≤ 1 → ∀ p ∈ domain T,
      (∫ s in (0:ℝ)..1, |g (evolve hT (s+v) p) - g (evolve hT s p)|^2) ≤ C*|v| := by
  obtain ⟨δ,hg⟩ := Table.exists_gapBound T hT
  obtain ⟨N,hN⟩ := exists_nat_gt (3/δ)
  rw [div_lt_iff₀ hg.1] at hN
  refine ⟨2+8*(N+1:ℝ),by positivity,?_⟩
  intro g hu v hv p hp
  let x := lift (evolve hT (-1) p)
  have hx : x ∈ T.Omega := evolve_maps hT (-1) hp
  have he : (2+8*(N+1:ℝ))*|v| = 2*|v| + ∑ _i ∈ Finset.range (N+1), 8*|v| := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  rw [he]
  refine integral_pulses (fun i => T.cTime x (i+1)-1) (fun _ => |v|) N _
    (by positivity) (fun _ => abs_nonneg _) (fun _ => sq_nonneg _)
    (fun _ => (PairRates.oscillation hu _ _).1) ?_
  intro s hs hi
  have ha : 0 ≤ s+v+1 := by linarith [hs.1,(abs_le.mp hv).1]
  have hb : 0 ≤ s+1 := by linarith [hs.1]
  refine (PairRates.oscillation hu _ _).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [shifted_position hp ha,shifted_position hp hb,project_dist hT
    _ (physical_omega (Table.flow_mem_Omega hx ha)) _ (physical_omega (Table.flow_mem_Omega hx hb))]
  refine (ciInf_le ⟨0,Set.forall_mem_range.mpr (fun _ => dist_nonneg)⟩ 0).trans_eq ?_
  simpa [tshift,lattice_zero] using shift_same hg hx.2.1 hN ⟨hs.1,hs.2.le⟩ hv hi

end Flows.Billiards3D.Section.Flight

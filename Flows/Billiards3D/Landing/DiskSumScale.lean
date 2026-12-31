import Flows.Billiards3D.Landing.DiskSumAverage

/-! # The scale of a single disk approximation -/

open Billiard3D MeasureTheory Set Metric Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Motion

variable {T : Table} {hT : T.FiniteHorizon} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
  {z : E2} {m ψ : E2 → ℝ} {κ : ℝ → ℝ} {G : Phase T → ℝ} {δ e C L B t : ℝ}

variable {P : Params} {h ε A K : ℝ} {ℓ : StdPair}

/-- The advance on a recent heir.
The interval from the preceding contact to the advanced front is shorter
than the minimum flight time. -/
theorem Recent.advance (hr : Recent T P ℓ) (ha : T.Adm P) (hh : room P h)
    (hT : T.FiniteHorizon) {u : E2} (hu : u ∈ ℓ.D) :
    (flow hT).act h (Motion.project hT (ℓ.phase u)) = Motion.project hT (flow0 h (ℓ.phase u)) := by
  obtain ⟨x,hx,_,he,hf,hs⟩ := (hr.heir.hasPast ha).base hu
  let r := T.back (ℓ.phase u)
  have ht : h+r < P.τmin := by
    unfold r
    linarith [hr.short u hu,hh.2.1,P.sf_pos,
      show P.τmin = 4*P.sf by unfold TableConst.sf; ring]
  have ht' : 0 ≤ r := P.sf_pos.le.trans hs
  have hw := Table.MPos_subset_M hx
  have heq : ℓ.phase u = flow0 r x := he
  have hp : (flow hT).act r (Motion.project hT x) = Motion.project hT (ℓ.phase u) := by
    rw [flow_lift hT _ (Table.M_subset_Omega hw),Motion.positive T ht',Table.flow_eq_flow0 hf]
    exact congrArg (Motion.project hT) heq.symm
  rw [← hp,← (flow hT).add,flow_lift hT _ (Table.M_subset_Omega hw),
    Motion.positive T (add_nonneg hh.1.le ht'),ha.const.sep.flow_eq ht hw,add_comm h r]
  exact congrArg (Motion.project hT) ((flow0_flow0 h r x).symm.trans (congrArg (flow0 h) heq.symm))

/-- Observation at zero tilt.
The time measured from the unadvanced front includes the advance. -/
theorem Recent.diskValue_eq (hr : Recent T P ℓ) (ha : T.Adm P) (hh : room P h)
    (hF : Centered P ℓ F h) (hu : ball z δ ⊆ domain F ℓ) (hk : Kernels z δ e C m ψ κ)
    (hT : T.FiniteHorizon) (G : Phase T → ℝ) (t : ℝ) :
    diskValue hT F (delay F ℓ h) (grad F ℓ) z m G t (0,0) =
      ∫ u, m u * G ((flow hT).act (t+h) (Motion.project hT (ℓ.phase (inv F ℓ u)))) := by
  unfold diskValue
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  by_cases hm : m u = 0
  · simp [hm]
  have hd := hu (hk.disk u hm)
  simp only [sub_zero,hF.advanced hd z,(flow hT).add,hr.advance ha hh hT (inv_mem hd).1]

/-- Cubic angular scale. -/
theorem disk_scale (hd : 0 < δ) (hε : 0 < ε) (hs : ε ≤ 1) (he : e = ε*δ^3) :
    Real.sqrt (e/δ) ≤ δ ∧ B/(δ*e)^6 = (B/ε^6)/δ^24 := by
  rw [he]
  constructor
  · rw [show ε * δ^3 / δ = ε * δ^2 by field_simp]
    exact (Real.sqrt_le_sqrt (mul_le_of_le_one_left (sq_nonneg δ) hs)).trans_eq
      (Real.sqrt_sq hd.le)
  field_simp

/-- A single disk.
Choose one density before the flow test and the observation time. -/
theorem disk_approximation (hd : 0 < δ) (hε : 0 < ε) (hs : ε ≤ 1) (he : e = ε*δ^3)
    (hA : 0 ≤ A) (hr : Regular (ball z δ) τ g K) (hk : Kernels z δ e C m ψ κ)
    (hρ : Smoothed hT F τ g z m ψ κ (B/(δ*e)^6))
    (ha : ∀ G L, FlowTest (flow hT) L G → ∀ t, A ≤ t → ∀ a : E2, ‖a‖ ≤ e →
      |diskRead hT F τ g z m κ G t a - diskRead hT F τ g z m κ G t 0| ≤
        A * L * Real.sqrt (e/δ)) :
    ∃ ρ : Phase T → ℝ, HolderControl ρ 1 ((B/ε^6)/δ^24) ∧
      ∀ G L, FlowTest (flow hT) L G → ∀ t, A ≤ t →
        |diskValue hT F τ g z m G t (0,0) -
          ∫ p, ρ p * G ((flow hT).act t p) ∂vol hT| ≤ (1+A) * L * δ := by
  obtain ⟨ρ,hb,_,_,hi⟩ := hρ
  obtain ⟨hc,hc'⟩ := disk_scale (B := B) hd hε hs he
  rw [hc'] at hb
  refine ⟨ρ,hb,fun G L hg t ht => ?_⟩
  rw [hi t G hg.measurable 1 hg.bound,abs_sub_comm]
  have hL := zero_le_one.trans hg.constant
  have hx := disk_tilt_error hr hk hg (ha G L hg t ht)
  refine (abs_sub_le _ (diskRead hT F τ g z m κ G t 0) _).trans
    ((add_le_add hx (disk_clock_error hr hk hg)).trans ?_)
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hc (mul_nonneg hA hL)) _).trans_eq (by ring)

end Flows.Billiards3D.Front.Rotation

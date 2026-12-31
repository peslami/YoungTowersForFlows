import Flows.Billiards3D.Transport.GuardArea
import Flows.Billiards3D.Rotation.RotationReady

/-! # Normalized loss for the tilted disk -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table Rotation Collision
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

/-- First loss for normalized plane area.
The measurable subset may impose further restrictions on the starting points. -/
theorem tilted_loss (hT : T.Adm P) (ha : Small T P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Plane} {τ : E2 → ℝ} {g : E2 → E2} {z a : E2}
      {r d L K B σ : ℝ} {A : Set E2},
      let q := front F τ g z a
      let p := velocity F g a
      let X := fun u => (F.Q u,p u)
      Surface P q p z d L → Realized T P q p z d r K B → r < d →
      (∀ u ∈ ball z r, |time τ z a u| ≤ P.sf) →
      σ ∈ Ioc (0:ℝ) (1/2) → 2*σ ≤ 3/4*T.rmin^2 →
      (∀ u ∈ ball z r, ∀ i w, -P.sf/2 ≤ -tanS (T.ctr i w) (X u) →
        |tanH (T.ctr i w) (T.radius i) (X u)| ≤ 2*σ →
          2*P.sf < -tanS (T.ctr i w) (X u)) →
      MeasurableSet A → (∀ u ∈ ball z r, u ∈ A → globalCut T P σ (X u) ≠ 1) →
      volume.real (ball z r ∩ A) / volume.real (ball z r) ≤ C*B*σ/r := by
  obtain ⟨C,hC,h⟩ := initial_loss hT ha
  refine ⟨C,hC,?_⟩
  intro F τ g z a r d L K B σ A q p X hs hq hr ht hσ he ahead hA hl
  obtain ⟨O,ho,hp,_,_,hb,hphase,harea⟩ := hq
  let m := patch O q z d r
  let Y := backCoord O q z d
  have hsub : m.D ⊆ coord O q z '' ball z d := image_mono (ball_subset_ball hr.le)
  have hy : ContinuousOn Y m.D := fun _ hu =>
    ((hs.inverse ho).2.2 _ (hsub hu)).continuousAt.continuousWithinAt
  have hu (ξ) (hξ : ξ ∈ m.D) : Y ξ ∈ ball z r ∧ m.phase ξ = (q (Y ξ),p (Y ξ)) := by
    obtain ⟨u,hv,rfl⟩ := hξ
    have hy' : Y (coord O q z u) = u := hs.back ho (ball_subset_ball hr.le hv)
    rw [hy']
    exact ⟨hv,(hphase _ hv).2⟩
  have hm := hp.isStdPairOf
  have hx (ξ) (hξ : ξ ∈ m.D) : ∃ t : ℝ, |t| ≤ P.sf ∧ (X ∘ Y) ξ = flow0 t (m.phase ξ) := by
    refine ⟨_,ht _ (hu _ hξ).1,?_⟩
    rw [(hu _ hξ).2]
    simp [flow0,q,p,front,X]
  have hg := h m hm σ hσ he (X ∘ Y) hx (fun ξ hξ => ahead _ (hu ξ hξ).1)
  have hn := hm.isGen.bdry_nonneg
  have hnn : 0 ≤ C*B*σ/r := by
    rw [show C*B*σ/r = C*σ*(B/r) by ring]
    exact mul_nonneg (mul_nonneg hC hσ.1.le) (hn.trans hb)
  apply (ENNReal.ofReal_le_ofReal_iff hnn).mp
  rw [area_eq hm.isGen.toIsGenStdPair hy harea hA]
  refine (measure_mono (show m.D ∩ Y ⁻¹' A ⊆ {ξ | globalCut T P σ ((X ∘ Y) ξ) ≠ 1}
    from fun ξ hξ => hl _ (hu _ hξ.1).1 hξ.2)).trans (hg.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left hb (mul_nonneg hC hσ.1.le)).trans_eq (by ring)

end Flows.Billiards3D.Front.Guard

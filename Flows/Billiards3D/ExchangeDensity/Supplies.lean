import Flows.Billiards3D.ExchangeDensity.HalfData
import Flows.Billiards3D.ExchangeDensity.RatioLimit

/-! # Closed half-word estimates at a fixed positive chart scale -/
open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {x : Positions} {i : ℤ} {n : ℕ} {α k : ℝ}

variable {c D s : ℝ}

/-- Actual states on the exchanged word. The position at n is fixed and the
velocity is the reflection of the preceding leg at that position. -/
theorem matched_data (d : Control T) (hf : FloorRule d k α c)
    (h : Joined (some n) w u x) (hp : Physical n w u x α k) (hk : 0 < k)
    (gw : Guarded w (-n) 0 α k) (gu : Guarded u 0 n α k)
    (hs : 0 < s) (hD : 0 < D)
    (hc : Close w x D)
    (hw : Weighted w x (-n) 0 s D) (hu : Weighted u x 0 n s D) :
    Crossed (some n) w u (states T (some n) x) ∧
    BothInputs w u (states T (some n) x) n c (3*exp s*D) s α := by
  obtain ⟨ht,hq⟩ := hp.realize d hk h
  have hn := h.middle n rfl
  have hvel (i : ℤ) (hl : -(n:ℤ) ≤ i) (hr : i < n) :
      (states T (some n) x i).2 = velocity x i := by
    have hi : Leg (some n) i := ⟨inside_iff.mpr ⟨hl,hr.le⟩,inside_iff.mpr ⟨by omega,by omega⟩⟩
    rw [states_eq _ _ hi]
    rfl
  have he : 1 ≤ exp s := one_le_exp_iff.mpr hs.le
  refine ⟨ht,?_,?_⟩
  · apply closed_data d hf ht.toSegment le_rfl hn.2.le hn.1
      (fun i hi => (splice_left w u hi.2).symm)
      (fun i hi => hq _ (inside_iff.mpr ⟨hi.1,hi.2.trans hn.2.le⟩))
      (fun i hi => hvel i hi.1 (hi.2.trans hn.2)) hw gw hp.past hs hD
    rw [hvel 0 hn.1.le hn.2,scale_zero,mul_one]
    exact hc.2.trans (le_mul_of_one_le_left hD.le (by linarith only [he]))
  apply closed_data d hf ht.toSegment hn.1.le le_rfl hn.2
    (fun i hi => (splice_right h.common hi.1).symm)
    (fun i hi => hq _ (inside_iff.mpr ⟨hn.1.le.trans hi.1,hi.2⟩))
    (fun i hi => hvel i (hn.1.le.trans hi.1) hi.2) hu gu hp.future hs hD
  let j : ℤ := (n:ℤ)-1
  have hj : j ∈ Ico 0 (n:ℤ) := by simp only [mem_Ico,j]; omega
  have hj' : j+1 = n := sub_add_cancel _ _
  have hg : Leg (some n) j :=
    ⟨inside_iff.mpr ⟨hn.1.le.trans hj.1,hj.2.le⟩,by rw [hj']; exact inside_right n⟩
  have heq : (states T (some n) x (j+1)).1 = u.q (j+1) := by
    rw [hq _ hg.2,hj',(h.ends n rfl).2]
  have hv := reflected_error ht.toSegment hg heq
  rw [hj',hvel j (hn.1.le.trans hj.1) hj.2] at hv
  have hh := scale_step hs.le j
  rw [hj'] at hh
  have hbound := (hu.vel j hj).trans (mul_le_mul_of_nonneg_left hh hD.le)
  exact hv.trans ((mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 3)).trans_eq
    (by ring))

/-- The data are intrinsic to the finite bridge and hence independent of
the choice of minimizing polygon or representation outside the window. -/
theorem BothInputs.transfer {p q : States} (hT : T.FiniteHorizon)
    (hp : Crossed (some n) w u p) (hq : Crossed (some n) w u q)
    (h : BothInputs w u p n c D s α) : BothInputs w u q n c D s α := by
  have he := hp.unique hq hT
  have aux (v : Orbit T) (i : ℤ) (hi : Inside (some n) i)
      (hi' : FiniteInput v (splice w u) p c D s α i) :
      FiniteInput v (splice w u) q c D s α i := by
    unfold FiniteInput FiniteSource.cosine at *
    rw [← he (show i ∈ {i | Inside (some n) i} from hi)]
    exact hi'
  exact ⟨fun i hi => aux w i (inside_iff.mpr ⟨hi.1,hi.2.trans (by omega)⟩) (h.1 i hi),
    fun i hi => aux u i (inside_iff.mpr ⟨le_trans (by omega) hi.1,hi.2⟩) (h.2 i hi)⟩

end Flows.Billiards3D.Section.Polygon
end

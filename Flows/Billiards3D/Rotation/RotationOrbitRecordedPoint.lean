import Flows.Billiards3D.Rotation.RotationOrbitRecorded
import Flows.Billiards3D.Transport.PartsRecord

/-! # Locating a recorded incidence by its outgoing state -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a u : E2} {r d L h : ℝ}
open Angular.Jacobian
local notation "X" => E3 × E3
variable {n : ℕ} {x : X} {s t c σ δ e θ : ℝ}

/-- Cosine of the reflected state.
The chart cosine can be read from the outgoing velocity alone. -/
theorem chart_cosine {W : StdGraph} {i : Fin T.k} {w : Fin 3 → ℤ}
    (h : T.ColPt P.toTableConst W r i w u) :
    T.HasCol (W.phase u) ∧
    ⟪(T.F (W.phase u)).2,T.nrm (T.F (W.phase u)).1⟫ = T.cosAt W i w u := by
  obtain ⟨j,ht,_,hn,_⟩ := h.hit
  have hh : T.IsCol (W.phase u) i w (T.tau1 (W.phase u)) := by
    rw [h.tau1_eq]
    refine ⟨P.sf_pos.trans_le h.le_tau,by rw [← ht]; exact j.on_sphere,?_⟩
    have hi := h.inner_neg
    rw [← hn,Hit.normal,real_inner_smul_right] at hi
    rw [← ht]
    exact neg_of_mul_neg_right hi (inv_pos.mpr (T.radius_pos i)).le
  have hcol : T.HasCol (W.phase u) := ⟨_,_,_,hh⟩
  have hm : T.F (W.phase u) ∈ T.M := MPos_subset_M (post_mem_MPos hcol (W.norm_vel u))
  refine ⟨hcol,?_⟩
  rw [← inner_star hm,star_F hcol,inner_neg_left,nrm_eq hh.2.1,← h.cos_eq,← hn,
    h.tau1_eq,← ht]
  rfl

/-- A retained collision has positive outgoing cosine.
This uses the cutoff attached to its incoming state. -/
theorem guard_cosine (ha : T.Adm P) (hx : x ∈ T.Omega) (hs : 0 < σ)
    (hcut : globalCut T P σ x ≠ 0) :
    P.κ * Real.sqrt σ ≤ ⟪(T.F x).2,T.nrm (T.F x).1⟫ := by
  obtain ⟨hc,ht⟩ := ha.const.flight x hx
  obtain ⟨i,w,hi⟩ := isCol_tau1 hc
  have hm : T.F x ∈ T.M := MPos_subset_M (post_mem_MPos hc hx.2.1)
  rw [← inner_star hm,star_F hc,inner_neg_left,nrm_eq hi.2.1]
  have hk : P.κ ≤ (T.radius i)⁻¹ := (le_inv_comm₀ P.κ_pos (T.radius_pos i)).mpr
    (ha.const.radius_le i)
  exact (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _)).trans
    (incidence hs hx.2.1 (hit hi) ht hcut).2

/-- Locating a recorded reflection.
At any intermediate starting time the next collision belongs to the
history up to index n if the record ends before collision n+1. -/
theorem record_index (ha : T.Adm P) (hx : x ∈ T.Omega) (ht : t < T.cTime x (n+1))
    (hr : Recorded T P x t c) :
    c = 1 ∨ ∃ j < n, c = ⟪(T.F^[j+1] x).2,T.nrm (T.F^[j+1] x).1⟫ := by
  rcases hr with he|⟨s,r,W,i,w,v,hs,hst,hy,hc,he⟩
  · exact Or.inl he
  obtain ⟨j,hj⟩ := ha.exists_nCol hx hs
  obtain ⟨hcol,hcos⟩ := chart_cosine hc
  rw [hy] at hcol hcos
  have hnext := hj.restart_hasCol.mp hcol
  have hτ : T.cTime x (j+1) = s + T.tau1 (W.phase v) := by
    simpa [cTime,hy] using hj.restart_cTime hnext 0
  have hlt : j < n := by
    by_contra! hge
    have hh := T.cTime_mono x (Nat.succ_le_succ hge)
    rw [hτ,hc.tau1_eq] at hh
    linarith only [hh,hst,ht,hc.s_nonneg]
  have hF : T.F (T.flow s x) = T.F^[j+1] x := hj.restart_iterate hnext 0
  exact Or.inr ⟨j,hlt,by rw [← hF,hcos,he]⟩

end Flows.Billiards3D.Front.Rotation

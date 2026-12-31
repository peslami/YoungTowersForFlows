import Flows.Billiards3D.Transport.EndLocalOrbitBranch

/-! # Joint regularity along a retained history -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.History
open Guard
local notation "J" => (E3 × E3) × ℝ
local notation "D" => E2 × ℝ
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a : E2} {d e ε θ L : ℝ} {n : ℕ} {x : D}

/-- Section and impact at the closure of retained parameters.
Even if the next cutoff vanishes, the section still has the previous cosine
bound and the first collision is free of any earlier grazing contact. -/
theorem section_hit (ha : T.Adm P) (hd : 0 < d) (he : 0 < e)
    (ht : θ ∈ Ioo (0:ℝ) 1) (h₀ : width d e θ 0 ≤ min (1/2) (P.κ^2))
    (hε : 0 < ε) (hgeo : OrbitMargin T P F τ g z d e ε)
    (hx : x ∈ closure (retained T P F τ g z a d e θ (n+1)))
    (h : ContinuousAt (raw T P F τ g z a n) x) :
    let y := raw T P F τ g z a n x
    (∃ K : Set J, IsCompact K ∧ EndLocal.Slice T P (decide (n = 0)) (P.sf+d)
      (width d e θ n) K ∧ y ∈ K ∩ closure {b | b ∈ K ∧ globalCut T P (width d e θ n) b.1 ≠ 0}) ∧
    ∃ i w, T.IsCol y.1 i w (T.tau1 y.1) ∧ T.ClearOff {(i,w)} y.1 (T.tau1 y.1) := by
  obtain ⟨K,hK,hS,hk⟩ := compact_states ha hd he ht (le_min_iff.mp h₀).2 le_rfl hε hgeo n
  let y := raw T P F τ g z a n x
  have hc : y ∈ closure {b | b ∈ K ∧ globalCut T P (width d e θ n) b.1 ≠ 0} := by
    apply h.continuousWithinAt.mem_closure hx
    intro p hp
    refine ⟨?_,hp.2.2 n (by omega)⟩
    simpa only [raw,add_zero] using hk _ hp.1 _ hp.2.1.le
      (fun hn => hp.2.2 (n-1) (by omega)) 0 (by simpa using hd.le)
  have hy : y ∈ K := (closure_minimal (s := {b | b ∈ K ∧ globalCut T P (width d e θ n) b.1 ≠ 0})
    (fun _ hb => hb.1) hK.isClosed) hc
  obtain ⟨i,w,hi⟩ := isCol_tau1 (ha.const.flight y.1 (EndLocal.regular ha hS hy).1).1
  exact ⟨⟨K,hK,hS,hy,hc⟩,i,w,hi,EndLocal.clear hS ha (width_pos hd he ht.1 n) ⟨hy,hc⟩ hi⟩

/-- Joint regularity at a retained history.
The local bound holds on a full neighborhood in position and tilt. -/
theorem smooth (ha : T.Adm P) (hd : 0 < d) (he : 0 < e)
    (ht : θ ∈ Ioo (0:ℝ) 1) (h₀ : width d e θ 0 ≤ min (1/2) (P.κ^2))
    (hε : 0 < ε) (hgeo : OrbitMargin T P F τ g z d e ε)
    (hs : Regular (ball z d) τ g L) (hx : x ∈ closure (retained T P F τ g z a d e θ n))
    (hu : x.1 ∈ ball z d) (hb : ‖x.2 • a‖ < e) :
    ContDiffAt ℝ 1 (raw T P F τ g z a n) x ∧
    ∃ s ∈ 𝓝 x, ∃ C, LipschitzOnWith C (fderiv ℝ (raw T P F τ g z a n)) s := by
  induction n with
  | zero => exact at_plane hgeo hs hu hb
  | succ n ih =>
    have h := ih (closure_mono (retained_mono (Nat.le_succ n)) hx)
    obtain ⟨i,w,hi,hc⟩ := (section_hit ha hd he ht h₀ hε hgeo hx h.1.continuousAt).2
    exact step ha hε hgeo hu hb hi hc h

end Flows.Billiards3D.Front.Rotation.History

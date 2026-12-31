import Flows.Billiards3D.Rotation.RotationOrbitDescendant
import Flows.Billiards3D.Transport.PartsPlaneArea

/-! # Matching the geometric inverse and the absolute clock -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a u : E2} {r d L h : ℝ}
variable {ℓ m : StdPair} {s t K : ℝ} {n : ℕ} {x v : E2}
open Angular.Jacobian

/-- Identification of the inverse chart.
The physical duration is fixed on the full chart. -/
theorem descendant_chart {A : ℝ} {ψ : E2 → E2} {c : E2 → ℝ}
    (ha : T.Adm P) (h : T.IsPre P ℓ) (H : Move T P ℓ m n t K)
    (hψ : Distorted T P ℓ m t A ψ c) (hv : v ∈ m.D) :
    T.xf P.sf m.toStdGraph v = (T.Fb P.sf)^[n] (T.xf P.sf ℓ.toStdGraph (ψ v)) ∧
      ∀ x ∈ m.D, ‖ℓ.pos (ψ v) - ℓ.pos (ψ x)‖ ≤ K * ‖m.pos v - m.pos x‖ := by
  obtain ⟨Y,hy⟩ := H.inverse
  have eq (x) (hx : x ∈ m.D) : ψ x = Y x :=
    ℓ.phase_injective (ha.flow_inj (h.mem_Omega ha (hψ.mem x hx))
      (h.mem_Omega ha (hy x hx).1) H.descent.time_nonneg
      ((hψ.phase x hx).symm.trans (hy x hx).2.1))
  rw [eq v hv]
  exact ⟨(hy v hv).2.2.1,fun x hx => by rw [eq x hx]; exact (hy v hv).2.2.2 x hx⟩

/-- Collision count prescribed by the move.
An individual trajectory can be periodic. A spurious count would
force a common period on the whole descendant. -/
theorem descendant_collisions (ha : T.Adm P) (h : T.IsPre P ℓ) (hm : T.IsPair P m)
    (H : Move T P ℓ m n t K) (hx : x ∈ ℓ.D) (hv : v ∈ m.D)
    (he : m.phase v = T.flow t (ℓ.phase x)) :
    T.NCol (ℓ.phase x) t n := by
  obtain ⟨j,hj⟩ := descent_count ha H.descent hm.std.isGen
  have eq {u v x : E2} (hu : u ∈ ℓ.D) (hx : x ∈ ℓ.D)
      (e : m.phase v = T.flow t (ℓ.phase u)) (e' : m.phase v = T.flow t (ℓ.phase x)) :
      u = x :=
    ℓ.phase_injective (ha.flow_inj (h.mem_Omega ha hu) (h.mem_Omega ha hx)
      H.descent.time_nonneg (e.symm.trans e'))
  obtain ⟨Y,hy⟩ := H.inverse
  have st (v) (hv : v ∈ m.D) :
      T.xf P.sf m.toStdGraph v = (T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph (Y v)) := by
    obtain ⟨u,hu,he',hn⟩ := hj v hv
    rw [← eq hu (hy v hv).1 he' (hy v hv).2.1]
    cases j with
    | zero =>
      have hf : ¬T.ColBy (ℓ.phase u) t := by simpa [cTime] using hn.2.2
      obtain ⟨w,r,hw⟩ := h.past ha hu
      have hp := (hw.free_flight P.sf_pos.le H.descent.time_nonneg hf).piFlat_eq P.sf_pos
      rw [← flow_eq_flow0 hf,← he'] at hp
      exact hp.trans (hw.piFlat_eq P.sf_pos).symm
    | succ j => exact (last_collision ha h hm hu hv he' hn).2.2
  have hjn : j = n := by
    rcases lt_trichotomy j n with lt|e|gt
    · refine (hm.not_periodic ha (p := n-j) (by omega) fun y hy' => ?_).elim
      conv_lhs => rw [st y hy']
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel lt.le,← (hy y hy').2.2.1]
    · exact e
    · refine (hm.not_periodic ha (p := j-n) (by omega) fun y hy' => ?_).elim
      conv_lhs => rw [(hy y hy').2.2.1]
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel gt.le,← st y hy']
  obtain ⟨u,hu,e,hn⟩ := hj v hv
  rwa [eq hu hx e he,hjn] at hn

/-- Duration from the rotated front.
The chart ends after the indexed section and strictly before the
following impact. -/
theorem descendant_duration (ha : T.Adm P) (hp : ‖velocity F g a u‖ = 1)
    (hc : Clear T P (front F τ g z a u,velocity F g a u)) (ht : |time τ z a u| ≤ P.sf)
    (h : T.IsPre P ℓ) (hm : T.IsPair P m) (H : Move T P ℓ m n t K)
    (hn : 0 < n) (hx : x ∈ ℓ.D) (hv : v ∈ m.D) (he : m.phase v = T.flow t (ℓ.phase x))
    (hu : ℓ.phase x = (front F τ g z a u,velocity F g a u)) :
    t = arrivalAt T P F τ g z a u n + height T P m v ∧
      t < T.cTime (front F τ g z a u,velocity F g a u) (n+1) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨hb,hl,_⟩ := last_collision ha h hm hx hv he
      (descendant_collisions ha h hm H hx hv he)
    rw [hu] at hb hl
    refine ⟨?_,hl⟩
    rw [arrivalAt_succ,(next_impact ha hp hc ht n).2,height,hb]
    ring

end Flows.Billiards3D.Front.Rotation

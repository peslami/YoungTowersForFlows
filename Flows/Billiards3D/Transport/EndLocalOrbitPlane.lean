import Flows.Billiards3D.Transport.EndLocalOrbit

/-! # Tilt and position at the plane -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.History
open Guard
local notation "J" => (E3 × E3) × ℝ
local notation "D" => E2 × ℝ
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a : E2} {d e ε θ L : ℝ} {n : ℕ} {x : D}

/-- Section state and time before time translation. -/
def raw (T : Table) (P : Params) (F : Plane) (τ : E2 → ℝ) (g : E2 → E2)
    (z a : E2) (n : ℕ) (p : D) : J :=
  (state T P F τ g z (p.2 • a) p.1 n,arrivalAt T P F τ g z (p.2 • a) p.1 n)

/-- Parameters retained up to the indicated section. -/
def retained (T : Table) (P : Params) (F : Plane) (τ : E2 → ℝ) (g : E2 → E2)
    (z a : E2) (d e θ : ℝ) (n : ℕ) : Set D :=
  {p | p.1 ∈ ball z d ∧ ‖p.2 • a‖ < e ∧
    ∀ i < n, globalCut T P (width d e θ i) (raw T P F τ g z a i p).1 ≠ 0}

/-- Regularity of the arrival time and gradient. -/
theorem graph {u : E2} (hs : Regular (ball z d) τ g L) (hu : u ∈ ball z d) :
    Smooth (fun v => (g v,τ v)) u := by
  obtain ⟨hg,ht⟩ := hs.smooth u hu
  have h : Smooth g u := by
    refine ⟨hg,ball z d,isOpen_ball.mem_nhds hu,⟨L,(norm_nonneg _).trans (hs.bound u hu)⟩,
      LipschitzOnWith.of_dist_le_mul ?_⟩
    intro v hv w hw
    simpa only [dist_eq_norm] using! hs.lip v hv w hw
  have h' : ContDiffAt ℝ 1 (fun v => innerSL ℝ (g v)) u :=
    (innerSL ℝ (E := E2)).contDiff.contDiffAt.comp u hg
  apply h.pair
  refine ⟨ht,(of_c1 h').congr ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hu] with v hv
  exact (hs.grad v hv).fderiv.symm

/-- Joint regularity at the initial section. -/
theorem at_plane (hgeo : OrbitMargin T P F τ g z d e ε) (hs : Regular (ball z d) τ g L)
    (hu : x.1 ∈ ball z d) (hb : ‖x.2 • a‖ < e) :
    Smooth (raw T P F τ g z a 0) x := by
  let k : D → D × D := fun p => (p,(g p.1,τ p.1))
  have hk : Smooth k x := (of_c2 contDiffAt_id).pair ((graph hs hu).comp (of_c2 contDiffAt_fst))
  let j : D × D → J := fun y =>
    ((F.Q y.1.1,lift F (y.2.1 + y.1.2 • a)),y.2.2 + ⟪y.1.2 • a,y.1.1-z⟫)
  have hj : ContDiffAt ℝ 2 j (k x) := by
    have hv : ContDiffAt ℝ 2 (fun y : D × D => y.2.1 + y.1.2 • a) (k x) := by fun_prop
    have ht := ((smooth_altitude (hgeo _ hu _ hb.le).1).of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).comp (k x) hv
    unfold j Plane.Q lift
    exact (ContDiffAt.prodMk (by fun_prop) (ContDiffAt.add (by fun_prop)
      (ht.smul contDiffAt_const))).prodMk
      (ContDiffAt.add (by fun_prop) (ContDiffAt.inner ℝ (by fun_prop) (by fun_prop)))
  exact (of_c2 hj).comp hk

end Flows.Billiards3D.Front.Rotation.History

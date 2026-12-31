import Flows.Billiards3D.Rotation.RotationOrbitCompactBound
import Flows.Billiards3D.Transport.GuardRelative

/-! # A single compact set for retained states at a fixed collision index -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a u : E2} {r d L h : ℝ}
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {t σ e θ ε : ℝ} {n : ℕ} {x : X}

/-- Compact slice containing a bounded set of section points.
The plane requires a common clearance margin. On later sections the
uniform cosine bound excludes grazing even at limit points. -/
theorem compact_slice (ha : T.Adm P) (F : Plane) (t R : ℝ) (hε : 0 < ε)
    (hs : 0 < σ) (n : ℕ) :
    ∃ K : Set J, IsCompact K ∧ EndLocal.Slice T P (decide (n=0)) t σ K ∧
      ∀ y ∈ closedBall (0:J) R,
      (n = 0 → y ∈ planeSlice T F t ε) →
      (0 < n → previous P y.1 ∈ T.MPos ∧ σ ≤ ⟪y.1.2,T.nrm (previous P y.1).1⟫) →
      y ∈ K := by
  by_cases hn : n = 0
  · rw [hn,decide_eq_true rfl]
    exact ⟨_,(isCompact_closedBall _ _).inter_right (closed_plane T F t ε),
      plane_slice hε inter_subset_right σ,fun _ hy hh _ => ⟨hy,hh rfl⟩⟩
  rw [decide_eq_false hn]
  exact ⟨_,(isCompact_closedBall _ _).inter_right (closed_section ha hs),
    fun _ hy => hy.2,fun _ hy _ hh => ⟨hy,hh (Nat.pos_of_ne_zero hn)⟩⟩

/-- Rotations in a common free region.
The direction and the signed time bounds hold simultaneously on the
whole open disk for all tilts through the prescribed radius. -/
def OrbitMargin (T : Table) (P : Params) (F : Plane) (τ : E2 → ℝ) (g : E2 → E2)
    (z : E2) (d e ε : ℝ) :=
  ∀ u ∈ ball z d, ∀ b : E2, ‖b‖ ≤ e → slope g b u ∈ region ∧ |time τ z b u| ≤ P.sf ∧
    ∀ s ∈ Icc (-P.sf) (2*P.sf), ∀ i w,
      T.radius i + ε ≤ ‖front F τ g z b u+s • velocity F g b u-T.ctr i w‖

/-- A common slice for all tilts.
Only the last factor before the current section is needed. -/
theorem compact_states (ha : T.Adm P) (hd : 0 < d) (he : 0 < e) (hw : θ ∈ Ioo (0:ℝ) 1)
    (h₀ : width d e θ 0 ≤ P.κ^2) (ht : P.sf+d ≤ t) (hε : 0 < ε)
    (hgeo : OrbitMargin T P F τ g z d e ε) (n : ℕ) :
    ∃ K : Set J, IsCompact K ∧ EndLocal.Slice T P (decide (n=0)) t (width d e θ n) K ∧
      ∀ u ∈ ball z d, ∀ b : E2, ‖b‖ ≤ e →
      (0 < n → globalCut T P (width d e θ (n-1)) (state T P F τ g z b u (n-1)) ≠ 0) →
      ∀ s : ℝ, |s| ≤ d → (state T P F τ g z b u n,arrivalAt T P F τ g z b u n+s) ∈ K := by
  obtain ⟨K,hK,hS,h⟩ := compact_slice ha F t
    (‖F.Q z‖ + d + 1 + P.sf + n*(P.τmax+P.sf)) hε (width_pos hd he hw.1 n) n
  refine ⟨K,hK,hS,?_⟩
  intro u hu b hb hk s hs
  obtain ⟨hv,hb',hm⟩ := hgeo u hu b hb
  obtain ⟨hp,hn⟩ := unit F hv
  have hc := clear_of_margin hε hm
  refine h _ (orbit_ball ha hp hc hb' hu hs n) ?_ ?_
  · rintro rfl
    have heq : ⟪F.Q u,F.N⟫ = ⟪F.q,F.N⟫ := by rw [Plane.Q,inner_add_left,F.perp,add_zero]
    refine ⟨hp,?_,(add_le_add (abs_le.mp hb').2 (abs_le.mp hs).2).trans ht,heq,hn⟩
    intro i w
    have hh := hm _ ⟨(abs_le.mp hb').1,by linarith [(abs_le.mp hb').2,P.sf_pos]⟩ i w
    rw [front,sub_add_cancel] at hh
    exact hh
  intro hpos
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  simp only [state_step ha hp hc hb']
  exact retained_section ha hd he hw h₀ (state_omega ha hp hc hb' k) (hk hpos)

/-- The compact slice on the common label space.
This includes the endpoint labels and all intermediate tilts. -/
theorem compact_orbit (ha : T.Adm P) (hd : 0 < d) (he : 0 < e) (hw : θ ∈ Ioo (0:ℝ) 1)
    (h₀ : width d e θ 0 ≤ P.κ^2) (ht : P.sf+d ≤ t) (hε : 0 < ε)
    (hgeo : OrbitMargin T P F τ g z d e ε) (n : ℕ) :
    ∃ K : Set J, IsCompact K ∧ EndLocal.Slice T P (decide (n=0)) t (width d e θ n) K ∧
      ∀ a : E2, ‖a‖ ≤ e → ∀ p : E2 × ℝ,
      (0 < n → χ T P F τ g z a d e θ (n-1) p ≠ 0) →
      ∀ s : ℝ, |s| ≤ d → (Guard.point T P F τ g z a d n p,
        arrivalAt T P F τ g z ((diskCoord z d p).2 • a) (diskCoord z d p).1 n+s) ∈ K := by
  obtain ⟨K,hK,hS,h⟩ := compact_states ha hd he hw h₀ ht hε hgeo n
  refine ⟨K,hK,hS,?_⟩
  intro a ha' p
  obtain ⟨hu,hl⟩ := diskCoord_mem z hd p
  have hb : ‖(diskCoord z d p).2 • a‖ ≤ e := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hl.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hl.2).trans ha'
  exact h _ hu _ hb

end Flows.Billiards3D.Front.Rotation

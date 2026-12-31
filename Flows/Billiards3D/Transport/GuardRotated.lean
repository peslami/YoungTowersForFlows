import Flows.Billiards3D.Transport.GuardAll
import Flows.Billiards3D.Rotation.RotationHeir

/-! # The same grazing estimate before and after the first impact -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table Rotation Collision
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

/-- Observation point at a fixed collision index.
The initial observation is at the plane, later ones on the shifted section. -/
def state (T : Table) (P : Params) (F : Plane) (τ : E2 → ℝ) (g : E2 → E2)
    (z a u : E2) (n : ℕ) : Phase :=
  if n = 0 then (F.Q u,velocity F g a u)
  else sectionAt T P n (front F τ g z a u,velocity F g a u)

/-- Uniform loss for all small disks and all collision indices. -/
theorem rotated_loss (hT : T.Adm P) (ha : Small T P)
    {A B K h L : ℝ} (hB : 0 ≤ B) (hg : Growth T P A B K)
    (hr : room P h) (hl : 0 ≤ L) :
    ∃ R ε C : ℝ, 1 < R ∧ 0 < ε ∧ 0 ≤ C ∧
    ∀ {F : Plane} {τ : E2 → ℝ} {g : E2 → E2} {z a : E2} {r : ℝ} {i : Fin T.k} {w : Fin 3 → ℤ},
      r ∈ Ioc (0:ℝ) ε → ‖a‖ ≤ ε → Incoming T P h L F τ g z (R*r) i w →
      ∀ n : ℕ, ∀ σ ∈ Ioc (0:ℝ) ε, ∀ U : Set E2, MeasurableSet U →
      (∀ u ∈ ball z r, u ∈ U → globalCut T P σ (state T P F τ g z a u n) ≠ 1) →
      volume.real (ball z r ∩ U) / volume.real (ball z r) ≤ C*σ/r := by
  obtain ⟨R,e,J,D,hR,he,_,hD,H⟩ := rotated_with_surface hT hr hl
  obtain ⟨C,hC,h₀⟩ := tilted_loss hT ha
  obtain ⟨C',hC',h₁⟩ := plane_growth hT ha hB hg
  have hf := P.sf_pos
  have hm := T.rmin_pos
  let ε := min (min (e/2) (P.sf/2)) (min (1/2) (3/8*T.rmin^2))
  refine ⟨R,ε,max (C*D) (C'*(1+D)),hR,by unfold ε; positivity,by positivity,?_⟩
  intro F τ g z a r i w hδ hₐ hi n σ hs U hu hloss
  have he' : ε ≤ e/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hf' : ε ≤ P.sf/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hσ : σ ∈ Ioc (0:ℝ) (1/2) :=
    ⟨hs.1,hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hσ' : 2*σ ≤ 3/4*T.rmin^2 := by
    have : σ ≤ 3/8*T.rmin^2 := hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨hsize,hsurf,hreal,hgeo⟩ := H F τ g z a r i w hδ.1
    (by linarith [hδ.2]) (by linarith) hi
  have hd := lt_mul_of_one_lt_left hδ.1 hR
  have hsmall : r ≤ 1 := hd.le.trans hsize
  by_cases hn : n = 0
  · subst n
    have ht (u) (hx : u ∈ ball z r) : |time τ z a u| ≤ P.sf := by
      have hv : ‖u-z‖ ≤ 1 := by
        rw [← dist_eq_norm]
        exact (mem_ball.mp hx).le.trans hsmall
      have hw := (abs_real_inner_le_norm a (u-z)).trans
        (mul_le_of_le_one_right (norm_nonneg _) hv)
      exact (abs_add_le _ _).trans (by
        linarith [hi.early u (ball_subset_ball hd.le hx),hr.2.1])
    have hb := h₀ hsurf hreal hd ht hσ hσ'
      (fun u hx j y hb hh => (hgeo u hx).2.2 j y hb (hh.trans (by linarith [hs.2])))
      hu (fun u hx hy => by simpa [state] using hloss u hx hy)
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1.le) hδ.1.le)
  have hb := h₁ hsurf hreal hd ⟨hδ.1,hsmall⟩ n (by omega) σ hσ hu
    (fun u hx hy => by simpa [state,hn] using hloss u hx hy)
  exact hb.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.1.le) hδ.1.le)

end Flows.Billiards3D.Front.Guard

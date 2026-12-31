import Flows.Billiards3D.Endpoints.RayArea

/-! # Identification of the finite area with the point source -/

open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {n : ℕ} {q v w : E3} {x : E3 × E3}

/-- Two recurrences for the same list of flights. -/
theorem shoot_route {i : ℤ} {u : Orbit T} {k : ℕ}
    (h : ∀ j ∈ Ioc i (i+k), u.ball j = z j) :
    shoot z i k = route u i k := by
  have hl (i : ℤ) (k : ℕ) :
      shoot z i (k+1) = shot (z (i+k+1)) ∘ shoot z i k := by
    induction k generalizing i with
    | zero => simp [shoot]
    | succ k ih =>
      rw [shoot,ih,show i+1+↑k+1 = i+↑(k+1:ℕ)+1 by omega]
      rfl
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hl,route,ih (fun j hj => h j ⟨hj.1,by have := hj.2; omega⟩),
      ← h _ ⟨by omega,by omega⟩]
    rfl

/-- The homogeneous area on a regular trajectory.
The correction for the last angle converts the transverse
determinant to area on the terminal ball. -/
theorem Matches.rayArea_eq (hT : T.FiniteHorizon)
    {u : Orbit T} (h : Matches z (n+1) u) :
    let m := n + 1
    rayArea z m (u.col (-(m:ℤ))) = jac u (-(m:ℤ)) (m+n) / u.cosine m := by
  intro m
  let i := -(m:ℤ)
  let k := m+n
  have he : i+(k:ℤ)+1 = (m:ℤ) := by unfold i k m; omega
  have ha : m+m = k+1 := by unfold k m; omega
  have hr : target z m (u.q i) = terminal u i k := by
    funext v
    rw [target,terminal,ha,shoot_route (u := u)]
    intro j hj
    apply h j
    obtain ⟨hj,hj'⟩ := hj
    exact inside_iff.mpr ⟨by omega,by omega⟩
  have hh : (u.q i,u.v i) ∈ passage z (-(m:ℤ)) (m+m) := h.segment.passage_mem
  have hd := ((rayChart_smooth hT hh).differentiableAt one_ne_zero).hasFDerivAt
  have hf := (hd.comp (u.v i) (f := fun v => (u.q i,v))
    (hasFDerivAt_prodMk_right (u.q i) (u.v i))).snd
  let g := wallNormal (Curvature.center u (i+k+1)) (u.radius (i+k+1)) ∘ terminal u i k
  have hg : (fun v => (rayChart z m (u.q i,v)).2) = radialMap g := by
    unfold rayChart g Curvature.center Orbit.radius
    rw [he,h m (inside_right m),← hr]
  have hv : u.v i ≠ 0 := norm_ne_zero_iff.mp ((u.v_unit _).trans_ne one_ne_zero)
  have hu : direct (u.v i) = u.v i := by simp [direct,u.v_unit]
  have ht := (terminal_diff u i k).differentiableAt
  have hs := radial_deriv (g := g) hv (by
    rw [hu]; exact (wallNormal_diff _ _ ht).differentiableAt)
  rw [hu,← hg] at hs
  have hl : rayLinear (fderiv ℝ (rayChart z m) (u.col i)) =
      expand (u.v i) (g (u.v i)) (fderiv ℝ g (u.v i)) := hf.unique hs
  have hw : g (u.v i) = u.normal (i+k+1) := by
    unfold g
    rw [Function.comp_apply,terminal_eq]
    rfl
  have hr' : T.radius (z m).1 = u.radius (i+k+1) := by rw [he,← h m (inside_right m)]; rfl
  unfold rayArea
  rw [hl,hr']
  change Curvature.area (u.v i) (g (u.v i)) (fderiv ℝ g (u.v i)) * _ = _
  have hw' : Curvature.area (u.v i) (g (u.v i)) (fderiv ℝ g (u.v i)) *
      u.radius (i+k+1)^2 = Curvature.area (u.v i) (g (u.v i)) (fderiv ℝ (terminal u i k) (u.v i)) := by
    apply wallNormal_area (u.radius_pos _) (u.v_unit _) _ ht
    · change across (u.v i) (g (u.v i)) _
      rw [hw]
      exact terminal_across _ _ _
    · change ‖g (u.v i)‖ = 1
      rw [hw,u.normal_unit]
  rw [hw',hw,terminal_area,he]

end Flows.Billiards3D.Section.Polygon

import Flows.Billiards3D.Transport.PartsPlaneBounds

/-! # Common bounds for the initial plane and later collision sections -/

open Billiard3D Set
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Angular

variable {P : Params} {h : ℝ}

/-- Bounds for the angular estimates only.
The parameters of the standard pairs and the table admissibility hypothesis stay fixed. -/
def angularBounds (P : Params) (hh : 0 ≤ h) (M : ℝ) : Params :=
  let c := min P.a (Transverse.lower P h)
  { P with
    a := c
    Z := max P.Z (max M ((1+Real.sqrt (1-4*c*P.b))/(2*P.b)))
    a_pos := lt_min P.a_pos (by
      have := P.a_pos
      have := P.b_pos
      unfold Transverse.lower
      positivity)
    a_le := (min_le_left _ _).trans P.a_le
    Z_ge := (le_max_right _ _).trans (le_max_right _ _) }

/-- Every later collision admits the common bounds. -/
theorem Chart.Impact.common {T : Table} {D : Set E2} {L d : ℝ} {N : E2 → End3}
    (hi : Chart.Impact T P D L d N) (hh : 0 ≤ h) (M : ℝ) :
    Chart.Impact T (angularBounds P hh M) D L d N := by
  obtain ⟨i,o,X,K,Y,hj,hv⟩ := hi
  refine ⟨i,o,X,K,Y,fun u hu => ?_,hv⟩
  obtain ⟨j,hp,hn,ht,hk,hK,hs,hz,ha,hy,he⟩ := hj u hu
  exact ⟨j,hp,hn,ht,hk.trans (le_max_left _ _),hK,hs,hz,fun v h₀ =>
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (ha v h₀),hy,he⟩

/-- The first plane admits the same angular estimates. -/
theorem Transverse.common {F : Plane} {ℓ : StdPair} {u a : E2} {M : ℝ}
    (hF : Centered P ℓ F h) (hu : u ∈ domain F ℓ) (ha : ‖a‖ ≤ 1/4) (hh : 0 ≤ h)
    (hM : ‖curvature F (grad F ℓ) a u‖ ≤ M) :
    let K := curvature F (grad F ℓ) a u
    let p := velocity F (grad F ℓ) a u
    let Q := angularBounds P hh M
    ‖K‖ ≤ Q.Z ∧ (∀ v, 0 ≤ ⟪v,K v⟫) ∧ (∀ v w, ⟪K v,w⟫ = ⟪v,K w⟫) ∧
    K p = 0 ∧ ∀ v, ⟪v,p⟫ = 0 → Q.a*‖v‖^2 ≤ ⟪v,K v⟫ := by
  obtain ⟨hz,_,hs,hK,hk⟩ := tilted_cone hF hu ha
  exact ⟨hM.trans ((le_max_left _ _).trans (le_max_right _ _)),hK,hs,hz,fun v hv =>
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hk v hv)⟩

end Flows.Billiards3D.Front.Rotation

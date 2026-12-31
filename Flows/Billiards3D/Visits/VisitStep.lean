import Flows.Billiards3D.Visits.VisitCompare
import Flows.Billiards3D.Geometry.Slope

/-! # VisitStep -/

open Billiard3D Real Set
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
open Curvature
variable {T : Table} {w u : Orbit T} {i : ℤ} {δ s e D : ℝ}

/-- Lifted distance at the collision, before identifying
points modulo lattice translations. -/
def separation (w u : Orbit T) (i : ℤ) := ‖u.q i-w.q i‖ + ‖u.v i-w.v i‖

/-- Common upper bound on flight lengths, reciprocal
radii and the reciprocal separation of distinct balls. -/
structure Uniform (T : Table) (δ D : ℝ) : Prop where
  sep : T.SepBound δ
  one : 1 ≤ D
  balls : δ⁻¹ ≤ D
  radii : ∀ j, (T.radius j)⁻¹ ≤ D
  flights : ∀ u : Orbit T, ∀ i, u.length i ≤ D

/-- Uniform exists. -/
theorem uniform_exists (hT : T.FiniteHorizon) : ∃ δ D, Uniform T δ D := by
  obtain ⟨δ,hd⟩ := T.exists_sepBound
  obtain ⟨L,hL⟩ := T.exists_tau1_le hT
  obtain ⟨R,_,hr⟩ := inverse_radius_bound T
  refine ⟨δ,max (max 1 δ⁻¹) (max R L),hd,(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),
    fun j => (hr j).trans ((le_max_left _ _).trans (le_max_right _ _)),fun u i => ?_⟩
  exact (hL _ (Table.M_subset_Omega (Table.MPos_subset_M (u.outgoing i)))).2.trans
    ((le_max_right _ _).trans (le_max_right _ _))

/-- A single smallness condition suffices both for the
discriminant and for the separation of balls. -/
theorem Uniform.small (H : Uniform T δ D) {c r : ℝ} (hr : 0 < r)
    (hR : r⁻¹ ≤ D) (hc : s ≤ c) (hc' : c ≤ 1) (hs : 0 < s)
    (he : 0 ≤ e) (h : 8*D*e < s^2) :
    e < s ∧ 2*e < r*c^2 ∧ 3*e < c*δ := by
  have hp := zero_lt_one.trans_le H.one
  have h₁ := le_mul_of_one_le_left he H.one
  have h₂ := mul_le_of_le_one_right hs.le (hc.trans hc')
  have h₃ := pow_le_pow_left₀ hs.le hc 2
  have h₄ : 1 ≤ D*r := by rwa [← inv_le_iff_one_le_mul₀ hr]
  have h₅ : 1 ≤ D*δ := (inv_le_iff_one_le_mul₀ H.sep.1).mp H.balls
  refine ⟨by nlinarith only [h,h₁,h₂,he],?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [h,h₁,he,h₃,mul_le_mul_of_nonneg_right h₄ (sq_nonneg c)]
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [h,h₁,h₂,he,hc,mul_le_mul_of_nonneg_left h₅ (hs.le.trans hc)]

/-- Propagate the ball label and the distance estimate
together. Only the reference orbit needs a lower clearance bound. -/
theorem Uniform.step (H : Uniform T δ D) (hb : w.ball i = u.ball i)
    (hf : w.Far i s) (hc : s ≤ w.cosine (i+1)) (hs : 0 < s)
    (h : 8*D^2*separation w u i < s^2) :
    w.ball (i+1) = u.ball (i+1) ∧
    separation w u (i+1) ≤ (16*D^2)*(w.cosine (i+1))⁻¹*separation w u i := by
  have hp := zero_lt_one.trans_le H.one
  let e := D*separation w u i
  have hg : 0 ≤ separation w u i := by unfold separation; positivity
  have he : 0 ≤ e := mul_nonneg hp.le hg
  have hR : (w.radius (i+1))⁻¹ ≤ D := H.radii _
  obtain ⟨h₁,h₂,h₃⟩ := H.small (w.radius_pos (i+1)) hR hc
    (w.cosine_le_one _) hs he (by unfold e; linarith only [h])
  have hl : ∀ t ∈ Icc 0 (u.length i), ‖u.line i t - w.line i t‖ ≤ e := by
    intro t ht
    apply line_error ht.1 (ht.2.trans (H.flights u i))
    unfold e separation
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) H.one) le_rfl
  have hq := contact_gap hb hf he h₁ h₂ hl
  have ha := (ball_of_near H.sep
    (lt_of_mul_lt_mul_left (hq.trans_lt h₃) (w.cosine_pos _).le)).symm
  refine ⟨ha,?_⟩
  have hv := (velocity_gap ha).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num)) (norm_nonneg _)))
  have h₄ : ‖u.v i-w.v i‖ ≤ e :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (le_mul_of_one_le_left hg H.one)
  have h₅ := (mul_le_of_le_one_left (norm_nonneg (u.v i-w.v i))
    (w.cosine_le_one (i+1))).trans h₄
  apply le_of_mul_le_mul_left _ (w.cosine_pos (i+1))
  rw [show w.cosine (i+1) * (16*D^2*(w.cosine (i+1))⁻¹*separation w u i) =
    16*D*e by unfold e; field_simp [(w.cosine_pos (i+1)).ne']]
  rw [separation]
  linarith only [hq,h₅,mul_le_mul_of_nonneg_left hv (w.cosine_pos (i+1)).le,
    mul_le_mul_of_nonneg_left hq hp.le,le_mul_of_one_le_left he H.one]

end Flows.Billiards3D.Section.Orbit

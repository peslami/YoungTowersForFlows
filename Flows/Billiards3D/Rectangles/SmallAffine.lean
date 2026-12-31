import Flows.Billiards3D.Rectangles.SmallAngleBound
import Flows.Billiards3D.Rectangles.SmallPhase

/-! # SmallAffine -/

open Billiard3D Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Curvature
variable {T : Table} {C H L : ℝ} {d : Control T}

namespace Angles
variable {F : PairFrame} {z : Orbit T} (h : Angles F z)

variable (hT : T.FiniteHorizon) (d : Control T)

/-- A single local bound on the cosine
reciprocal and the curvature operators at the center. -/
structure Size (d : Control T) (z : Orbit T) (C : ℝ) : Prop where
  two : 2 ≤ C
  diameter : bound d ≤ C
  angle : (z.cosine 0)⁻¹ ≤ C
  radial : (z.radius 0)⁻¹ ≤ C
  unstable_le : ‖unstable z 0‖ ≤ C
  stable_le : ‖stable z 0‖ ≤ C

/-- Choose the bound before the return spacing,
using only the incidence constant and the table. -/
theorem common {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ (z : Orbit T), e ≤ z.cosine 0 → Size d z C := by
  obtain ⟨R,hr⟩ := bounds d
  let C := max (max 2 (bound d)) (max e⁻¹ (max R (5*R*e⁻¹)))
  have h₁ : 2 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : bound d ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : e⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : max R (5*R*e⁻¹) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have h₅ := (le_max_left _ _).trans h₄
  refine ⟨C,h₁,fun z hz => ?_⟩
  have hc := one_div_le_one_div_of_le he hz
  simp only [one_div] at hc
  exact ⟨h₁,h₂,hc.trans h₃,(hr.radius _).trans h₅,
    (Split.limit_norm d z hr hc).trans ((le_max_right _ _).trans h₄),
    (Split.stable_norm d z).trans (hr.short.trans h₅)⟩

/-- Matrix. -/
def matrix : Coordinates ≃ₗ[ℝ] Coordinates :=
  h.change.trans (Split.atCollision hT d (axis z) z).transform

/-- Factor. -/
def factor (C : ℝ) := (1+C)*(1+C*(1+C))

/-- Metric. -/
theorem metric (hs : Size d z C) (p : Coordinates) :
    ‖h.matrix hT d p‖ ≤ factor C*‖p‖ ∧ ‖p‖ ≤ factor C*‖h.matrix hT d p‖ := by
  have hh := hs.two
  have hc : 1 ≤ C := by linarith
  have hu := Split.collision_bounds hT d (axis z) z hc hs.unstable_le hs.diameter (h.change p)
  have hi := h.inverse hs.angle (h.change p)
  rw [LinearEquiv.symm_apply_apply] at hi
  have ht : 0 ≤ 1+C*(1+C) := by positivity
  constructor
  · refine hu.1.trans ?_
    rw [factor,mul_comm (1+C),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h.upper p).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg p))) ht
  refine hi.trans ?_
  rw [factor,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu.2 (by positivity)

/-- Local affine coordinates with the prescribed
origin in the fixed section chart. -/
def affine (hs : Size d z C) (hl : factor C ≤ L) (o : Coordinates) : Local L where
  linear := h.matrix hT d
  origin := o
  upper p := (h.metric hT d hs p).1.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  lower p := (h.metric hT d hs p).2.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

end Angles

end Flows.Billiards3D.Section

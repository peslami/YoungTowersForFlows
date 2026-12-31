import Flows.Billiards3D.Rotation.SmoothBlend

/-! # Gluing exact values and angular derivatives -/

open Billiard3D MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Smoothing
open Rotation
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {K : Set J} {M : ℝ} {φ : J → ℝ}

variable {V : J → E3 → ℝ} {H G b : J → ℝ} {y : J}

/-- Prescribed derivatives at a state.
Only variations tangent to the unit sphere of velocities are prescribed. -/
def Matches (φ : J → ℝ) (V : J → E3 → ℝ) (H : J → ℝ) (y : J) :=
  H y = φ y ∧ FlatAt H y ∧ ∀ a : E3, ⟪a,y.1.2⟫ = 0 → angularTest H y a = V y a

/-- Derivative of a weighted interpolation.
On the overlap the derivative of the cutoff multiplies a zero difference. -/
theorem exact_deriv (hb : ContDiff ℝ 1 b) (hh : ContDiff ℝ 1 H) (hg : ContDiff ℝ 1 G)
    (hr : ∀ y, b y ∈ Icc (0:ℝ) 1) (v : J) (w : ℝ)
    (h₁ : b y ≠ 0 → H y = φ y ∧ fderiv ℝ H y v = w)
    (h₂ : b y ≠ 1 → G y = φ y ∧ fderiv ℝ G y v = w) :
    fderiv ℝ (blend b H G) y v = w := by
  rw [blend_deriv hb hh hg]
  by_cases h : b y = 0
  · rw [endpoint hr (.inl h),h,(h₂ (by simp [h])).2]
    simp
  by_cases h' : b y = 1
  · rw [endpoint hr (.inr h'),h',(h₁ h).2]
    simp
  rw [(h₁ h).1,(h₁ h).2,(h₂ h').1,(h₂ h').2]
  ring

/-- Preservation of the prescribed data. -/
theorem blend_matches (hb : ContDiff ℝ 1 b) (hh : ContDiff ℝ 1 H) (hg : ContDiff ℝ 1 G)
    (hr : ∀ y, b y ∈ Icc (0:ℝ) 1)
    (h₁ : b y ≠ 0 → Matches φ V H y) (h₂ : b y ≠ 1 → Matches φ V G y) :
    Matches φ V (blend b H G) y := by
  refine ⟨?_,exact_deriv hb hh hg hr _ _ (φ := φ)
    (fun h => ⟨(h₁ h).1,(h₁ h).2.1⟩) (fun h => ⟨(h₂ h).1,(h₂ h).2.1⟩),
    fun a ha => exact_deriv hb hh hg hr _ _ (φ := φ)
      (fun h => ⟨(h₁ h).1,(h₁ h).2.2 a ha⟩) (fun h => ⟨(h₂ h).1,(h₂ h).2.2 a ha⟩)⟩
  unfold blend
  by_cases h : b y = 0
  · simp [h,(h₂ (by simp [h])).1]
  by_cases h' : b y = 1
  · simp [h',(h₁ h).1]
  rw [(h₁ h).1,(h₂ h').1]
  ring

end Flows.Billiards3D.Front.Smoothing

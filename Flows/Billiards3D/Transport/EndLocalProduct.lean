import Flows.Billiards3D.Transport.EndLocalPatch

/-! # Product rule for the retained return -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard Smoothing
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x : X} {σ t : ℝ} {initial : Bool}
    {K : Set J} {a : J} {H : J → ℝ} {V : X → E3 → ℝ}

/-- The retained value. -/
def retainedValue (T : Table) (P : Params) (σ : ℝ) (H : J → ℝ) (a : J) :=
  globalCut T P σ a.1 * H (nextSection T P a)

/-- The retained angular variation. -/
def retainedAngle (T : Table) (P : Params) (σ : ℝ) (H : J → ℝ)
    (V : X → E3 → ℝ) (R : J → E3 → ℝ) (a : J) (w : E3) :=
  V a.1 w * H (nextSection T P a) + globalCut T P σ a.1 * R a w

/-- Product rule at one point. -/
theorem test_product {f g : J → ℝ} (hf : DifferentiableAt ℝ f a)
    (hg : DifferentiableAt ℝ g a) (v : J) :
    fderiv ℝ (f*g) a v = fderiv ℝ f a v * g a + f a * fderiv ℝ g a v := by
  rw [fderiv_mul hf hg]
  simp
  ring

/-- Local agreement on the retained set and on its boundary.
At a zero of the cutoff both the value and the angular variation vanish. -/
theorem retained_match {f : J → J} {g : J → ℝ} {R : J → E3 → ℝ}
    (hg : DifferentiableAt ℝ g a) (hf : DifferentiableAt ℝ f a)
    (hm : Matches (fun y => globalCut T P σ y.1) (fun y => V y.1) g a)
    (hv : globalCut T P σ a.1 = 0 → ∀ w, V a.1 w = 0)
    (hh : ContDiff ℝ 1 H) (ht : globalCut T P σ a.1 ≠ 0 →
      f a = nextSection T P a ∧ Smoothing.FlatAt (H ∘ f) a ∧
        ∀ w, angularTest (H ∘ f) a w = R a w) :
    Matches (retainedValue T P σ H) (retainedAngle T P σ H V R) (g*(H ∘ f)) a := by
  obtain ⟨he,hl,hw⟩ := hm
  dsimp only at he hw
  have hc := (hh.differentiable one_ne_zero _).comp a hf
  unfold Matches retainedValue retainedAngle Smoothing.FlatAt angularTest at *
  simp only [test_product hg hc,Pi.mul_apply,he,hl,zero_mul,zero_add]
  by_cases hz : globalCut T P σ a.1 = 0
  · simp only [hz,zero_mul,add_zero,true_and]
    intro w hw'
    rw [hw w hw',hv hz w,zero_mul,zero_mul]
  obtain ⟨h₁,h₂,h₃⟩ := ht hz
  simp only [Function.comp_apply,h₁,h₂,mul_zero,h₃,true_and]
  exact fun w hw' => by rw [hw w hw']

end Flows.Billiards3D.Front.Rotation.Transport

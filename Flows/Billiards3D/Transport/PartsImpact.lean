import Flows.Billiards3D.Transport.PartsChart
import Flows.Billiards3D.Transport.AngularSection

/-! # Cutoff differentiation at fixed elapsed time -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Angular
local notation "Phase" => E3 × E3
variable {r s : ℝ}
/-- Transverse derivative of a lifted test.
The independent position and height are fixed. -/
def verticalTest (φ : Phase → ℝ) (x : Phase) (w : E3) :=
  fderiv ℝ φ x (0,w)

/-- Derivative of a weighted observation at one impact. -/
theorem product_at_hit {o w : E3} {x : Phase} {K : Mat} (j : Hit o r x)
    (hr : 0 < r) (hp : ‖x.2‖ = 1) (hi : ⟪x.2,j.normal⟫ < 0) (hs : 0 ≤ s)
    (hsym : ∀ v w, ⟪K v,w⟫ = ⟪v,K w⟫) (hz : K x.2 = 0)
    (hK : ∀ v, ⟪v,x.2⟫ = 0 → 0 ≤ ⟪v,K v⟫) (hw : ⟪w,x.2⟫ = 0)
    {f φ : Phase → ℝ} (hf : DifferentiableAt ℝ f x)
    (hφ : DifferentiableAt ℝ φ (flowOne o r (j.τ+s) x)) :
    let U := flowOne o r (j.τ+s)
    let y := tangent r⁻¹ j.normal x.2 j.τ s K w
    let N := normalMap r⁻¹ j.normal x.2 j.τ s K w
    verticalTest (f * (φ ∘ U)) x w =
      verticalTest f x w * φ (U x) +
      f x * (fderiv ℝ (φ ∘ U) x (y,K y) + verticalTest φ (U x) N) := by
  intro U y N
  have hu := (j.fderiv_flowOne hr hi (j.τ+s)).1
  have he := (through_hit j hr hp hi hs le_rfl hsym hz
    (fun v hv => by simpa using hK v hv) hw).1
  unfold verticalTest U
  rw [fderiv_mul hf (hφ.comp x hu),fderiv_comp x hφ hu]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,Function.comp_apply,he,map_add,smul_eq_mul]
  unfold y N
  ring

/-- Impact at fixed elapsed time. -/
structure ImpactTest where
  o : E3
  r : ℝ
  s : ℝ
  x : Phase
  w : E3
  K : Mat
  j : Hit o r x
  cut : Phase → ℝ
  test : Phase → ℝ
  hr : 0 < r
  hp : ‖x.2‖ = 1
  hi : ⟪x.2,j.normal⟫ < 0
  hs : 0 ≤ s
  symm : ∀ v w, ⟪K v,w⟫ = ⟪v,K w⟫
  zero : K x.2 = 0
  pos : ∀ v, ⟪v,x.2⟫ = 0 → 0 ≤ ⟪v,K v⟫
  perp : ⟪w,x.2⟫ = 0
  smooth : DifferentiableAt ℝ cut x
  smooth' : DifferentiableAt ℝ test (flowOne o r (j.τ+s) x)

namespace ImpactTest

/-- Map. -/
def map (a : ImpactTest) := flowOne a.o a.r (a.j.τ+a.s)
/-- Input. -/
def input (a : ImpactTest) := verticalTest (a.cut * (a.test ∘ a.map)) a.x a.w
/-- Output. -/
def output (a : ImpactTest) := verticalTest a.test (a.map a.x)
  (normalMap a.r⁻¹ a.j.normal a.x.2 a.j.τ a.s a.K a.w)

/-- Tangential. -/
def tangential (a : ImpactTest) :=
  let y := tangent a.r⁻¹ a.j.normal a.x.2 a.j.τ a.s a.K a.w
  fderiv ℝ (a.test ∘ a.map) a.x (y,a.K y)

/-- Split. -/
theorem split (a : ImpactTest) :
    a.input = verticalTest a.cut a.x a.w * a.test (a.map a.x) +
      a.cut a.x * (a.tangential + a.output) :=
  product_at_hit a.j a.hr a.hp a.hi a.hs a.symm a.zero a.pos a.perp a.smooth a.smooth'

end ImpactTest

/-- One itinerary at fixed tilt and clock offset. -/
structure Slice where
  m : E2 → ℝ
  χ : E2 → ℝ
  η : E2 → ℝ
  φ : E2 → ℝ
  Y : Fin 2 → E2 → ℝ
  v : Fin 2 → E2
  incoming : E2 → ℝ
  outgoing : E2 → ℝ
  vanish : ∀ᵐ u, m u ≠ 0 → χ u = 0 → incoming u = 0 ∧ η u = 0
  lift : ∀ᵐ u, m u ≠ 0 → χ u ≠ 0 → ∃ a : ImpactTest,
    incoming u = a.input ∧ outgoing u = a.output ∧
    χ u = a.cut a.x ∧ η u = verticalTest a.cut a.x a.w ∧ φ u = a.test (a.map a.x) ∧
    fderiv ℝ φ u (∑ i, Y i u • v i) = a.tangential
  test : ∀ i, ∀ x ∈ tsupport (flux m χ Y i), ContDiffAt ℝ 1 φ x
  smooth : ∀ i, LocallyLipschitz (flux m χ Y i)
  compact : ∀ i, HasCompactSupport (flux m χ Y i)
  cutoff : Integrable (fun u => m u * η u * φ u)
  normal : Integrable (fun u => m u * χ u * outgoing u)

namespace Slice

/-- Before. -/
def before (a : Slice) := ∫ u, a.m u * a.incoming u
/-- After. -/
def after (a : Slice) := ∫ u, a.m u * a.χ u * a.outgoing u
/-- Signed. -/
def signed (a : Slice) := ∫ u, correction a.m a.χ a.η a.Y a.v u * a.φ u

/-- Step. -/
theorem step (a : Slice) : a.before = a.after + a.signed := by
  rw [before,after,signed,← parts a.test a.smooth a.compact a.cutoff a.normal]
  apply integral_congr_ae
  filter_upwards [a.vanish,a.lift] with u hv hl
  by_cases h : a.m u = 0
  · simp [h]
  by_cases hc : a.χ u = 0
  · simp [hc,(hv h hc).1,(hv h hc).2]
  obtain ⟨z,hi,ho,hχ,hη,hφ,hy⟩ := hl h hc
  rw [hi,ho,hχ,hη,hφ,hy,z.split]

end Slice

end Flows.Billiards3D.Front.Rotation

module

public import Flows.Anosov.Plante.CircuitPrimitive
public import Flows.Anosov.Geometry.CircuitPull

/-! # The strong directions in an adapted chart -/

@[expose] public section
open Manifold Bundle Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}
  {p : M} {z : Coordinates}

/-- Kernel of the normalized form.
Decompose an arbitrary tangent vector along the strong plane and the generator. -/
theorem θ_zero_iff (A : Flow M) (p : M) (v : TangentSpace I₃ p) :
    A.θ p v = 0 ↔ v ∈ A.stable p ⊔ A.unstable p := by
  refine ⟨fun h => ?_,A.θ_zero⟩
  have hv : v ∈ A.stable p ⊔ Submodule.span ℝ {A.X p} ⊔ A.unstable p :=
    A.splitting p ▸ Submodule.mem_top
  rw [sup_right_comm] at hv
  obtain ⟨w,hw,u,hu,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [map_add,A.θ_zero hw,map_smul,A.θ_X,smul_eq_mul,mul_one,zero_add] at h
  simpa only [h,zero_smul,add_zero] using hw

/-- Coordinate expression on the disk.
Evaluate the linear functional on the two coordinate vectors. -/
theorem pull_linear (A : Flow M) (b : Chart M) (u v : ℝ × ℝ) :
    A.pull b u v = (A.coefficients b).linear u v := by
  have he : v = v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [he,map_add,map_smul,map_smul]
  change v.1 * _ + v.2 * _ = A.pull b u (1,0) * v.1 + A.pull b u (0,1) * v.2
  ring



/-- Differentiability of the chart.
Use openness of its source. -/
theorem Adapted.forward (hb : A.Adapted b) (hp : p ∈ b.source) :
    MDifferentiableAt I₃ Iᶜ b p :=
  (hb.2.1.mdifferentiableOn one_ne_zero).mdifferentiableAt (b.open_source.mem_nhds hp)

/-- Left inverse differential.
Differentiate the identity on the source. -/
theorem Adapted.left (hb : A.Adapted b) (hp : p ∈ b.source) (v : TangentSpace I₃ p) :
    mfderiv Iᶜ I₃ b.symm (b p) (mfderiv I₃ Iᶜ b p v) = v := by
  refine (mfderiv_comp_apply p (hb.back (b.map_source hp)) (hb.forward hp) v).symm.trans ?_
  have he : b.symm ∘ b =ᶠ[𝓝 p] id :=
    eventuallyEq_of_mem (b.open_source.mem_nhds hp) (fun _ hx => b.left_inv hx)
  rw [he.mfderiv_eq,mfderiv_id]
  rfl

/-- Right inverse differential.
Differentiate the identity on the target. -/
theorem Adapted.right (hb : A.Adapted b) (hz : z ∈ b.target) (v : Coordinates) :
    mfderiv I₃ Iᶜ b (b.symm z) (mfderiv Iᶜ I₃ b.symm z v) = v := by
  refine (mfderiv_comp_apply z (hb.forward (b.map_target hz)) (hb.back hz) v).symm.trans ?_
  have he : b ∘ b.symm =ᶠ[𝓝 z] id :=
    eventuallyEq_of_mem (b.open_target.mem_nhds hz) (fun _ hx => b.right_inv hx)
  rw [he.mfderiv_eq,mfderiv_id]
  rfl

/-- Tangent vector in coordinates.
Apply the differential of the adapted chart. -/
def Adapted.chartVector (b : Chart M) (p : M) (v : TangentSpace I₃ p) : Coordinates :=
  mfderiv I₃ Iᶜ b p v

/-- Injectivity of the chart differential.
Use its left inverse. -/
theorem Adapted.injective (hb : A.Adapted b) (hp : p ∈ b.source) :
    Function.Injective (Adapted.chartVector b p) := by
  intro v w he
  exact (hb.left hp v).symm.trans ((congrArg (mfderiv Iᶜ I₃ b.symm (b p)) he).trans (hb.left hp w))

/-- Coordinate formula for the one-form.
Add the time component to the pullback on the disk. -/
theorem Adapted.coordinates (hb : A.Adapted b) (hp : p ∈ b.source) (v : TangentSpace I₃ p) :
    A.θ p v = (A.coefficients b).linear (b p).1 (Adapted.chartVector b p v).1 + (Adapted.chartVector b p v).2 := by
  have he := hb.pull (u := (b p).1) (t := (b p).2) (b.map_source hp)
    (Adapted.chartVector b p v).1 (Adapted.chartVector b p v).2
  rw [A.pull_linear] at he
  refine Eq.trans ?_ he
  rw [← θ_cast (A := A) (b.left_inv hp)]
  exact congrArg (A.θ p) (hb.left hp v).symm

/-- Uniqueness in the strong plane.
The two transverse components determine the remaining time component. -/
theorem Adapted.unique (hb : A.Adapted b) (hp : p ∈ b.source) {v : TangentSpace I₃ p}
    (h : A.θ p v = 0) (h₁ : (Adapted.chartVector b p v).1.1 = 0)
    (h₂ : (Adapted.chartVector b p v).1.2 = 0) : v = 0 := by
  have he : (Adapted.chartVector b p v).1 = 0 := Prod.ext h₁ h₂
  rw [hb.coordinates hp v,he,map_zero,zero_add] at h
  apply hb.injective hp
  have hz : Adapted.chartVector b p 0 = 0 := map_zero (mfderiv I₃ Iᶜ b p)
  rw [hz]
  exact Prod.ext he h

/-- Stable direction.
Within the strong plane set the first component to zero. -/
theorem Adapted.stable (hb : A.Adapted b) (hp : p ∈ b.source) {v : TangentSpace I₃ p} :
    v ∈ A.stable p ↔ A.θ p v = 0 ∧ (Adapted.chartVector b p v).1.1 = 0 := by
  refine ⟨fun hv => ⟨A.θ_zero (Submodule.mem_sup_left hv),(hb.2.2.2.2 p hp).1 v hv⟩,?_⟩
  rintro ⟨he,hx⟩
  obtain ⟨s,hs,u,hu,rfl⟩ := Submodule.mem_sup.mp ((A.θ_zero_iff _ _).mp he)
  have h₁ : (Adapted.chartVector b p s).1.1 = 0 := (hb.2.2.2.2 p hp).1 s hs
  have h₂ : (Adapted.chartVector b p u).1.1 = 0 := by
    have he : Adapted.chartVector b p (s+u) = Adapted.chartVector b p s + Adapted.chartVector b p u :=
      map_add (mfderiv I₃ Iᶜ b p) s u
    rw [he,Prod.fst_add,Prod.fst_add,h₁,zero_add] at hx
    exact hx
  have hz := hb.unique hp (A.θ_zero (Submodule.mem_sup_right hu)) h₂ ((hb.2.2.2.2 p hp).2 u hu)
  rwa [hz,add_zero]

/-- Unstable direction.
Within the strong plane set the second component to zero. -/
theorem Adapted.unstable (hb : A.Adapted b) (hp : p ∈ b.source) {v : TangentSpace I₃ p} :
    v ∈ A.unstable p ↔ A.θ p v = 0 ∧ (Adapted.chartVector b p v).1.2 = 0 := by
  refine ⟨fun hv => ⟨A.θ_zero (Submodule.mem_sup_right hv),(hb.2.2.2.2 p hp).2 v hv⟩,?_⟩
  rintro ⟨he,hy⟩
  obtain ⟨s,hs,u,hu,rfl⟩ := Submodule.mem_sup.mp ((A.θ_zero_iff _ _).mp he)
  have h₂ : (Adapted.chartVector b p u).1.2 = 0 := (hb.2.2.2.2 p hp).2 u hu
  have h₁ : (Adapted.chartVector b p s).1.2 = 0 := by
    have he : Adapted.chartVector b p (s+u) = Adapted.chartVector b p s + Adapted.chartVector b p u :=
      map_add (mfderiv I₃ Iᶜ b p) s u
    rw [he,Prod.fst_add,Prod.snd_add,h₂,add_zero] at hy
    exact hy
  have hz := hb.unique hp (A.θ_zero (Submodule.mem_sup_left hs)) ((hb.2.2.2.2 p hp).1 s hs) h₁
  rwa [hz,zero_add]


end Flows.Anosov.Flow

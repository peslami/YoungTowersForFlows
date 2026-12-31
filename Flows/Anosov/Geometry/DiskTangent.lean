module

public import Flows.Anosov.Geometry.DiskTrajectory
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Differential of the flow from a transverse disk -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Normal
open Flows.Anosov.Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {p : M} {x : Coordinates} {η t : ℝ}
variable {u : ℝ × ℝ} {h : ℝ}

/-- Derivative along a disk.
Vary the disk point at fixed elapsed time. -/
theorem horizontal (hb : Smooth b) (hx : (u,h) ∈ b.target)
    (hy : A.act t (b.symm (u,h)) ∈ b.source)
    (hd : DifferentiableAt ℝ (diskFlow A b h) (u,t)) (w : ℝ × ℝ) :
    fderiv ℝ (diskFlow A b h) (u,t) (w,0) =
      coords b (A.act t (b.symm (u,h)))
        (A.push t (b.symm (u,h)) (mfderiv Iᶜ I₃ b.symm (u,h) (w,0))) := by
  have h₁ := backward_regular A hb hb (t := -t) hx (by simpa using hy)
  have hr := backward_apply A hb hb (t := -t) hx (by simpa using hy) (w,0)
  unfold backward at h₁ hr
  rw [neg_neg] at h₁ hr
  have hl := hd.hasFDerivAt.comp u (hasFDerivAt_prodMk_left (𝕜 := ℝ) u t)
  have hh := (h₁.differentiableAt (by decide)).hasFDerivAt.comp u
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) u h)
  have he := hl.unique hh
  exact (DFunLike.congr_fun he w).trans hr

/-- Derivative along time.
Vary elapsed time at fixed initial point. -/
theorem time_vector (hb : Smooth b) (hy : A.act t (b.symm (u,h)) ∈ b.source)
    (hd : DifferentiableAt ℝ (diskFlow A b h) (u,t)) :
    fderiv ℝ (diskFlow A b h) (u,t) (0,1) =
      coords b (A.act t (b.symm (u,h))) (A.X (A.act t (b.symm (u,h)))) :=
  (hd.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const _ u).prodMk (hasDerivAt_id' t))).unique (trajectory_deriv A hb hy)

/-- Decomposition in disk and time coordinates.
Combine the horizontal and vertical derivatives by linearity. -/
def components (A : Flow M) (b : Chart M) (p : M) (v : TangentSpace I₃ p) : Coordinates :=
  (plane A b p v,(coords b p v).2 / (coords b p (A.X p)).2)

/-- Transport through the disk coordinates.
Split a tangent vector into its transverse and flow components. -/
theorem push_vector (hb : Smooth b) (hx : (u,h) ∈ b.target)
    (hy : A.act t (b.symm (u,h)) ∈ b.source)
    (hd : DifferentiableAt ℝ (diskFlow A b h) (u,t))
    (hX : (velocity A b (u,h)).2 ≠ 0) (v : TangentSpace I₃ (b.symm (u,h))) :
    fderiv ℝ (diskFlow A b h) (u,t) (components A b (b.symm (u,h)) v) =
      coords b (A.act t (b.symm (u,h))) (A.push t (b.symm (u,h)) v) := by
  let p := b.symm (u,h)
  let s := (coords b p v).2 / (coords b p (A.X p)).2
  have h₁ : mfderiv Iᶜ I₃ b.symm (u,h) (coords b p v) = v := by
    have h₀ := hb.left (b.map_target hx) v
    rw [b.right_inv hx] at h₀
    exact h₀
  have h₂ : mfderiv Iᶜ I₃ b.symm (u,h) (coords b p (A.X p)) = A.X p := by
    have h₀ := hb.left (b.map_target hx) (A.X p)
    rw [b.right_inv hx] at h₀
    exact h₀
  have h₃ : mfderiv Iᶜ I₃ b.symm (u,h) (plane A b p v,0) + s • A.X p = v := by
    have he := congrArg (mfderiv Iᶜ I₃ b.symm (u,h))
      (decompose (A := A) (b := b) (p := p) (v := v) hX)
    erw [map_add,map_smul,h₁,h₂] at he
    exact he.symm
  have hv : components A b p v = (plane A b p v,0) + s • (show Coordinates from (0,1)) := by
    simp [components,s]
  rw [hv,map_add,map_smul,horizontal hb hx hy hd,time_vector hb hy hd]
  have h₄ := congrArg (A.push t p) h₃
  rw [map_add,map_smul] at h₄
  have h₅ : A.push t p (A.X p) = A.X (A.act t p) := A.generator_invariant t p
  rw [h₅] at h₄
  rw [← h₄,map_add,map_smul]
  rfl

/-- Invertible differential at time zero.
Surjectivity follows from transverse decomposition and the inverse chart identity. -/
theorem disk_bijective (hb : Smooth b) (hx : (u,h) ∈ b.target)
    (hd : DifferentiableAt ℝ (diskFlow A b h) (u,0))
    (hX : (velocity A b (u,h)).2 ≠ 0) :
    Function.Bijective (fderiv ℝ (diskFlow A b h) (u,0)) := by
  let L := fderiv ℝ (diskFlow A b h) (u,0)
  have hs : Function.Surjective L := by
    intro w
    have hy : A.act 0 (b.symm (u,h)) ∈ b.source := by
      rw [A.zero]
      exact b.map_target hx
    refine ⟨_,(push_vector hb hx hy hd hX (mfderiv Iᶜ I₃ b.symm (u,h) w)).trans ?_⟩
    have he : A.act 0 = id := funext A.zero
    rw [push,he,mfderiv_id]
    exact hb.right hx w
  exact ⟨(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mpr hs,hs⟩

end Flows.Anosov.Flow.Normal

module

public import Flows.Anosov.Geometry.Model
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The normalized form annihilating the strong directions -/

@[expose] public section
open Manifold Bundle Set
open scoped ContDiff Topology
noncomputable section
namespace Flows.Anosov.Flow

local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Transversality of the generator.
Two lines cannot span the three-dimensional tangent space. -/
theorem transverse (x : M) : A.X x ∉ A.stable x ⊔ A.unstable x := by
  intro h
  have ht : A.stable x ⊔ A.unstable x = ⊤ := by
    have hh := A.splitting x
    rw [sup_right_comm, sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h))] at hh
    exact hh
  obtain ⟨_,v,_,hx,_,hv⟩ := A.stable_line x
  obtain ⟨_,w,_,hy,_,hw⟩ := A.unstable_line x
  have hs : Module.finrank ℝ (A.stable x) = 1 := by
    rw [(hv x hx).2,finrank_span_singleton (hv x hx).1]
  have hu : Module.finrank ℝ (A.unstable x) = 1 := by
    rw [(hw x hy).2,finrank_span_singleton (hw x hy).1]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (A.stable x) (A.unstable x)
  have hd : Module.finrank ℝ (TangentSpace I₃ x) = 3 := by
    change Module.finrank ℝ Space = 3
    rw [finrank_euclideanSpace]
    rfl
  rw [ht,finrank_top,hd,hs,hu] at hdim
  omega

/-- Existence of the normalized form.
Separate the image of the generator from zero in the quotient by the strong plane. -/
theorem form_exists (x : M) :
    ∃ f : TangentSpace I₃ x →ₗ[ℝ] ℝ, f (A.X x) = 1 ∧
      ∀ v ∈ A.stable x ⊔ A.unstable x, f v = 0 := by
  let L := A.stable x ⊔ A.unstable x
  have hx : L.mkQ (A.X x) ≠ 0 := fun he => A.transverse x ((Submodule.Quotient.mk_eq_zero L).mp he)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℝ hx
  refine ⟨φ.comp L.mkQ,hφ,fun v hv => ?_⟩
  change φ (L.mkQ v) = 0
  rw [show L.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hv,map_zero]

/-- Normalized form.
Choose the covector vanishing on the strong plane and taking the generator to one. -/
def θ (x : M) : TangentSpace I₃ x →ₗ[ℝ] ℝ := (A.form_exists x).choose

/-- Normalization.
Evaluate the covector on the generator. -/
theorem θ_X (x : M) : A.θ x (A.X x) = 1 := (A.form_exists x).choose_spec.1

/-- Kernel condition.
The form vanishes on the sum of both strong lines. -/
theorem θ_zero {x : M} {v : TangentSpace I₃ x} (hv : v ∈ A.stable x ⊔ A.unstable x) :
    A.θ x v = 0 := (A.form_exists x).choose_spec.2 v hv

/-- Invariance of the generator.
Differentiate the commutation of a fixed-time map and the trajectory at time zero. -/
theorem generator_invariant (t : ℝ) (x : M) :
    mfderiv I₃ I₃ (A.act t) x (A.X x) = A.X (A.act t x) := by
  have h (x : M) : mfderiv I₁ I₃ (fun s => A.act s x) 0 1 = A.X x := by
    rw [(A.trajectories x 0).mfderiv]
    change (1 : ℝ) • A.X (A.act 0 x) = A.X x
    rw [one_smul,A.zero]
  have he : A.act t ∘ (fun s => A.act s x) = (fun s => A.act s (A.act t x)) := by
    ext s
    simp only [Function.comp_apply,A.add,add_comm t]
  have H := mfderiv_comp_apply_of_eq 0 ((A.spatial t).mdifferentiable (by decide) x)
    (A.trajectories x 0).mdifferentiableAt (A.zero x) 1
  rw [he,h,h] at H
  exact H.symm


/-- Uniqueness of the normalized form.
The three directions span the tangent space. -/
theorem θ_unique (x : M) (f : TangentSpace I₃ x →ₗ[ℝ] ℝ) (hX : f (A.X x) = 1)
    (hs : ∀ v ∈ A.stable x, f v = 0) (hu : ∀ v ∈ A.unstable x, f v = 0) :
    f = A.θ x := by
  ext v
  have hv : v ∈ A.stable x ⊔ Submodule.span ℝ {A.X x} ⊔ A.unstable x :=
    A.splitting x ▸ Submodule.mem_top
  obtain ⟨w,hw,u,hu',rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨s,hs',a,ha,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp ha
  rw [map_add,map_add,map_smul,hs _ hs',hu _ hu',hX,map_add,map_add,map_smul,
    A.θ_X,A.θ_zero (Submodule.mem_sup_left hs'),A.θ_zero (Submodule.mem_sup_right hu')]

/-- Invariance of the form.
The pullback has the same values on all three summands. -/
theorem θ_invariant (t : ℝ) (x : M) (v : TangentSpace I₃ x) :
    A.θ (A.act t x) (mfderiv I₃ I₃ (A.act t) x v) = A.θ x v := by
  let f := (A.θ (A.act t x)).comp (mfderiv I₃ I₃ (A.act t) x).toLinearMap
  have he : f = A.θ x := by
    refine A.θ_unique x f ?_ (fun w hw => ?_) (fun w hw => ?_)
    · change A.θ (A.act t x) (mfderiv I₃ I₃ (A.act t) x (A.X x)) = 1
      rw [A.generator_invariant,A.θ_X]
    · exact A.θ_zero (Submodule.mem_sup_left ((A.invariant t x w).1.mp hw))
    · exact A.θ_zero (Submodule.mem_sup_right ((A.invariant t x w).2.mp hw))
  exact DFunLike.congr_fun he v

end Flows.Anosov.Flow

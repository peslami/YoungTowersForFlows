module

public import Flows.Anosov.Equilibrium.AppendixLocalLine

/-! # Global uniqueness of unit speed unstable parametrizations -/

@[expose] public section
open Set Manifold Filter Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ σ : ℝ → M} {x : ℝ}

/-- Comparing two tangent vectors.
Use the model space only after identifying the base points. -/
theorem velocity_pair (p q : M) (u v : Space) :
    (⟨p,u⟩ : TangentBundle I₃ M) = ⟨q,v⟩ ↔ p = q ∧ u = v := by
  constructor
  · intro h
    have he : p = q := congrArg Bundle.TotalSpace.proj h
    subst q
    exact ⟨rfl,congrArg (fun z : TangentBundle I₃ M => (z.2 : Space)) h⟩
  rintro ⟨rfl,rfl⟩
  rfl

/-- Continuity of the lifted velocity.
View the tangent as a continuous curve in the total tangent bundle. -/
theorem velocity_continuous (h : ∀ z, A.UnitAt γ z) :
    letI := A.smooth
    Continuous (fun z => (⟨γ z,curveVelocity γ z⟩ : TangentBundle I₃ M)) := by
  let := A.smooth
  apply continuous_iff_continuousAt.mpr
  intro z
  have ht := (h z).smooth.continuousAt_tangentMap le_rfl
    (x₀ := (⟨z,1⟩ : TangentBundle I₁ ℝ))
  have he : Continuous (fun t : ℝ => (⟨t,1⟩ : TangentBundle I₁ ℝ)) :=
    (tangentBundleModelSpaceHomeomorph I₁).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact ht.comp (f := fun t : ℝ => (⟨t,1⟩ : TangentBundle I₁ ℝ)) he.continuousAt

/-- Separation in the tangent bundle.
Compare the projections first and then the two vectors in a common trivialization. -/
theorem tangent_separation (A : Flow M) :
    letI := A.smooth
    T2Space (TangentBundle I₃ M) := by
  let := A.smooth
  apply t2_iff_nhds.mpr
  intro x y h
  have hp : Continuous (fun z : TangentBundle I₃ M => z.1) := FiberBundle.continuous_proj Space (TangentSpace I₃)
  have he : x.1 = y.1 := tendsto_nhds_unique
    ((hp.continuousAt (x := x)).mono_left inf_le_left)
    ((hp.continuousAt (x := y)).mono_left inf_le_right)
  let e := (trivializationAt Space (TangentSpace I₃) x.1).toOpenPartialHomeomorph
  have hx : x ∈ e.source := (trivializationAt Space (TangentSpace I₃) x.1).mem_source.mpr
    (mem_baseSet_trivializationAt _ _ _)
  have hy : y ∈ e.source := (trivializationAt Space (TangentSpace I₃) x.1).mem_source.mpr
    (by rw [← he]; exact mem_baseSet_trivializationAt _ _ _)
  exact e.injOn hx hy (tendsto_nhds_unique ((e.continuousAt hx).mono_left inf_le_left)
    ((e.continuousAt hy).mono_left inf_le_right))

/-- Global uniqueness.
Equality of the lifted velocities defines a closed set. Local uniqueness makes it open. -/
theorem global_line (h : ∀ z, A.UnitAt γ z) (g : ∀ z, A.UnitAt σ z)
    (he : γ x = σ x) (hv : curveVelocity γ x = curveVelocity σ x) :
    γ = σ := by
  let := A.smooth
  let := tangent_separation A
  let S := {z | (⟨γ z,curveVelocity γ z⟩ : TangentBundle I₃ M) = ⟨σ z,curveVelocity σ z⟩}
  have hc : IsClosed S := isClosed_eq (velocity_continuous h) (velocity_continuous g)
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨ha,hb⟩ := (velocity_pair _ _ _ _).mp hz
    have hh := local_line (Filter.Eventually.of_forall h) (Filter.Eventually.of_forall g) ha hb
    filter_upwards [hh.eventuallyEq_nhds] with t ht
    exact (velocity_pair _ _ _ _).mpr ⟨ht.eq_of_nhds,by unfold curveVelocity; rw [ht.mfderiv_eq]; rfl⟩
  have hu := IsClopen.eq_univ (show IsClopen S from ⟨hc,ho⟩)
    ⟨x,(velocity_pair _ _ _ _).mpr ⟨he,hv⟩⟩
  funext t
  exact ((velocity_pair _ _ _ _).mp (show t ∈ S by rw [hu]; trivial)).1

end Flows.Anosov.Flow

module

public import Flows.Anosov.Passages.PassageJacobian
public import Mathlib.LinearAlgebra.Determinant

/-! # Existence of the absolute Jacobian -/

@[expose] public section
open Manifold Bundle
noncomputable section
namespace Flows.Anosov.Passage
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {V : Volume M} {p : M} {T J : ℝ}

/-- Ratio on a basis.
Extend the volume ratio from one frame to all triples by the determinant formula. -/
theorem ratio_basis {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F)
    (U : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (W : F [⋀^Fin 3]→ₗ[ℝ] ℝ)
    (e : Module.Basis (Fin 3) ℝ E) (h : U e ≠ 0) (v : Fin 3 → E) :
    |W (fun i => L (v i))| = |W (fun i => L (e i))| / |U e| * |U v| := by
  have ha (G : E [⋀^Fin 3]→ₗ[ℝ] ℝ) : G v = G e * e.det v := by
    exact congrArg (fun K : E [⋀^Fin 3]→ₗ[ℝ] ℝ => K v) (G.eq_smul_basis_det e)
  have hb : W (fun i => L (v i)) = W (fun i => L (e i)) * e.det v := ha (W.compLinearMap L)
  rw [hb,ha U,abs_mul,abs_mul,← mul_assoc,div_mul_cancel₀ _ (abs_pos.mpr h).ne']

/-- Unique absolute Jacobian.
Evaluate the ratio on a basis with nonzero volume. -/
theorem Reference.exists_jacobian (h : Reference A V) (p : M) (T : ℝ) :
    ∃! J : ℝ, Jacobian A V T p J := by
  let e : Module.Basis (Fin 3) ℝ (TangentSpace I₃ p) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := (mfderiv I₃ I₃ (A.act T) p).toLinearMap
  have hn := h.nonzero p e e.linearIndependent
  refine ⟨|V (A.act T p) (fun i => L (e i))| / |V p e|,?_,?_⟩
  · intro v
    exact ratio_basis L _ _ e hn v
  intro j hj
  exact (eq_div_iff (abs_pos.mpr hn).ne').mpr (hj e).symm

end Flows.Anosov.Passage

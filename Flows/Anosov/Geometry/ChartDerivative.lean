module

public import Flows.Anosov.Geometry.ChartIteration
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Differentiating the graph transform -/

@[expose] public section
open Filter Set
open scoped Topology
noncomputable section
namespace Flows.Anosov.Charts
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} {B : E → E} {u v : E → ℝ} {x : E} {s : ℝ}

/-- Constant term.
Keep the slope fixed while differentiating in the base. -/
def term (F : E × ℝ → ℝ) (B : E → E) (z : E × ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ F (B z.1,z.2)).comp ((ContinuousLinearMap.inl ℝ E ℝ).comp (fderiv ℝ B z.1))

/-- Linear coefficient.
Pull the old derivative back by the inverse base map and multiply
by the derivative in the slope coordinate. -/
def multiplier (F : E × ℝ → ℝ) (B : E → E) (z : E × ℝ) :
    (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  fderiv ℝ F (B z.1,z.2) (0,1) •
    (ContinuousLinearMap.compL ℝ E E ℝ).flip (fderiv ℝ B z.1)

/-- Slope derivative.
Restrict the total derivative to the vertical line. -/
theorem fiber (hf : DifferentiableAt ℝ F (x,s)) :
    fderiv ℝ F (x,s) (0,1) = deriv (fun r => F (x,r)) s := by
  have h := hf.hasFDerivAt.comp s (hasFDerivAt_prodMk_right (𝕜 := ℝ) x s)
  exact h.hasDerivAt.deriv.symm

/-- Norm of the linear coefficient.
Bound the composition by the product of the two operator norms. -/
theorem multiplier_bound (hf : DifferentiableAt ℝ F (B x,s)) :
    ‖multiplier F B (x,s)‖ ≤ |deriv (fun r => F (B x,r)) s| * ‖fderiv ℝ B x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro L
  change ‖fderiv ℝ F (B x,s) (0,1) • L.comp (fderiv ℝ B x)‖ ≤ _
  rw [norm_smul,fiber hf,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((L.opNorm_comp_le _).trans_eq (mul_comm _ _))
    (abs_nonneg _)

/-- Affine derivative formula.
The chain rule uses the update only on a neighborhood of the point. -/
theorem derivative (hb : DifferentiableAt ℝ B x) (hu : DifferentiableAt ℝ u (B x))
    (hf : DifferentiableAt ℝ F (B x,u (B x)))
    (hv : v =ᶠ[𝓝 x] fun y => F (B y,u (B y))) :
    DifferentiableAt ℝ v x ∧ fderiv ℝ v x =
      term F B (x,u (B x)) + multiplier F B (x,u (B x)) (fderiv ℝ u (B x)) := by
  have h := (hf.hasFDerivAt.comp x (hb.hasFDerivAt.prodMk
    (hu.hasFDerivAt.comp x hb.hasFDerivAt))).congr_of_eventuallyEq hv
  refine ⟨h.differentiableAt, h.fderiv.trans ?_⟩
  apply ContinuousLinearMap.ext
  intro y
  let a := fderiv ℝ B x y
  let r := fderiv ℝ u (B x) a
  let L := fderiv ℝ F (B x,u (B x))
  change L (a,r) = L (a,0) + L (0,1) * r
  have he : (a,r) = (a,0) + r • ((0,1) : E × ℝ) := by simp
  rw [he,map_add,map_smul,smul_eq_mul,mul_comm r]

/-- Scaled differential.
Represent the multiplier by precomposition on the dual space. -/
def matrix (F : E × ℝ → ℝ) (B : E → E) (z : E × ℝ) : E →L[ℝ] E :=
  fderiv ℝ F (B z.1,z.2) (0,1) • fderiv ℝ B z.1

/-- Action on a functional.
Move the scalar through the linear functional. -/
theorem multiplier_apply (z : E × ℝ) (L : E →L[ℝ] ℝ) :
    multiplier F B z L = L.comp (matrix F B z) := by
  ext y
  simp [matrix, multiplier]

/-- Variation of the multiplier.
Control the operator difference by the difference of the scaled differentials. -/
theorem multiplier_sub (z w : E × ℝ) :
    ‖multiplier F B z - multiplier F B w‖ ≤ ‖matrix F B z - matrix F B w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro L
  rw [sub_apply,multiplier_apply,multiplier_apply,← ContinuousLinearMap.comp_sub]
  exact (L.opNorm_comp_le _).trans_eq (mul_comm _ _)

/-- Regularity of the coefficients.
Two continuous derivatives of the input maps supply one for the coefficients. -/
theorem coefficients (hb : ContDiffAt ℝ 2 B x) (hf : ContDiffAt ℝ 2 F (B x,s)) :
    ContDiffAt ℝ 1 (term F B) (x,s) ∧ ContDiffAt ℝ 1 (matrix F B) (x,s) := by
  have h₁ : ContDiffAt ℝ 1 (fun z : E × ℝ => fderiv ℝ B z.1) (x,s) :=
    (hb.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).comp _
      contDiffAt_fst
  have h₂ : ContDiffAt ℝ 1 (fun z : E × ℝ => fderiv ℝ F (B z.1,z.2)) (x,s) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).comp (x,s) (f := fun z : E × ℝ => (B z.1,z.2))
      (((hb.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp _ contDiffAt_fst).prodMk
        contDiffAt_snd)
  constructor
  · exact h₂.clm_comp (contDiffAt_const.clm_comp h₁)
  · exact (h₂.clm_apply contDiffAt_const).smul h₁

end Flows.Anosov.Charts

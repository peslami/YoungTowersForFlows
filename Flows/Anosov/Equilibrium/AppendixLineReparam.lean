module

public import Flows.Anosov.Equilibrium.AppendixLineCoordinate
public import Flows.Anosov.Records.RecordsUnitArc

/-! # Reparametrizing an unstable line after transport -/

@[expose] public section
open Set Manifold Real Metric MeasureTheory Bundle
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ : ℝ → M} {f : ℝ → ℝ} {a : ℝ} {D : LeafDistance A ℝ a}

/-- Change of parameter with reciprocal speed.
The new velocity is tangent to the same unstable line and has length one. -/
theorem RegularCurve.reparam (h : A.RegularCurve γ) (hf : ContDiff ℝ 1 f)
    (hd : ∀ x, HasDerivAt f (A.arcSpeed γ (f x))⁻¹ x) :
    A.RegularCurve (γ ∘ f) ∧ ∀ x, A.arcSpeed (γ ∘ f) x = 1 := by
  have ha (x : ℝ) := h (f x) (f x + 1) (lt_add_one _)
  have hi (x : ℝ) := left_mem_Icc.mpr (lt_add_one (f x)).le
  have hs (x : ℝ) := (ha x).smooth _ (hi x)
  have he (x : ℝ) : mfderiv I₁ I₃ (γ ∘ f) x 1 =
      (A.arcSpeed γ (f x))⁻¹ • mfderiv I₁ I₃ γ (f x) 1 := by
    rw [mfderiv_comp_apply x ((hs x).mdifferentiableAt one_ne_zero)
      (hf.contMDiff.mdifferentiable one_ne_zero x),mfderiv_eq_fderiv,(hd x).hasFDerivAt.fderiv,
      ← map_smul]
    congr 1
    change (1:ℝ) * _ = _ * (1:ℝ)
    rw [one_mul,mul_one]
  have hu (x : ℝ) : A.arcSpeed (γ ∘ f) x = 1 := by
    have hp := (ha x).positive _ (hi x)
    rw [arcSpeed,he,Function.comp_apply,A.len_smul,abs_of_pos (inv_pos.mpr hp)]
    exact inv_mul_cancel₀ hp.ne'
  refine ⟨fun x y hxy => ⟨hxy,fun z _ => (hs z).comp z (hf.contMDiff z),?_,?_⟩,hu⟩
  · intro z _
    rw [he]
    exact (A.unstable _).smul_mem _ ((ha z).tangent _ (hi z))
  intro z _
  rw [hu]
  exact one_pos

/-- Length of a reparametrized interval.
Compare path lengths to move the endpoints through the parameter change. -/
theorem RegularCurve.reparam_length (h : A.RegularCurve γ) (g : A.RegularCurve (γ ∘ f))
    (hf : Monotone f) (hd : Differentiable ℝ f) {x y : ℝ} (hxy : x < y)
    (hxy' : f x < f y) :
    A.arcCoord (γ ∘ f) x y = A.arcCoord γ (f x) (f y) := by
  let := A.metric
  have hg : ContMDiffOn I₁ I₃ 1 γ (Icc (f x) (f y)) :=
    fun z hz => ((h _ _ hxy').smooth z hz).contMDiffWithinAt
  have hl := pathELength_comp_of_monotoneOn hxy.le (hf.monotoneOn (Icc x y))
    hd.differentiableOn (hg.mdifferentiableOn one_ne_zero)
  rw [Records.length_between (g _ _ hxy) (left_mem_Icc.mpr hxy.le)
    (right_mem_Icc.mpr hxy.le) hxy.le, Records.length_between (h _ _ hxy')
    (left_mem_Icc.mpr hxy'.le) (right_mem_Icc.mpr hxy'.le) hxy'.le] at hl
  have hz (k : ℝ → M) (w : ℝ) : A.arcCoord k w w = 0 := by simp [arcCoord]
  rw [hz,hz,sub_zero,sub_zero] at hl
  exact (ENNReal.ofReal_eq_ofReal_iff (dist_nonneg.trans (g.length_eq hxy).2)
    (dist_nonneg.trans (h.length_eq hxy').2)).mp hl

end Flows.Anosov.Flow

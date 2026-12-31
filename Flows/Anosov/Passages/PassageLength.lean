module

public import Flows.Anosov.Passages.PassageUniform

/-! # Length contraction for curves tangent to a strong bundle -/

@[expose] public section
open Set Real Manifold MeasureTheory Bundle
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Passage
open Flow
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {γ : ℝ → M} {s K D : ℝ}
    {L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}

/-- Length of a curve.
Use the Riemannian length over the unit interval. -/
def length (A : Flow M) (γ : ℝ → M) : ℝ≥0∞ :=
  let := A.metric
  pathELength I₃ γ 0 1

/-- Strong tangency.
Require differentiability of the curve with tangent vectors in the chosen bundle. -/
structure Tangent (L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)) (γ : ℝ → M) : Prop where
  regular : ContMDiffOn I₁ I₃ 1 γ (Icc 0 1)
  direction : ∀ t ∈ Ioo (0:ℝ) 1, mfderiv I₁ I₃ γ t 1 ∈ L (γ t)

/-- Contraction of length.
Integrate the bound for vectors in the strong bundle. -/
theorem Tangent.contract (h : Tangent L γ) (hc : Plante.Contracts A L s K) :
    length A (A.act s ∘ γ) ≤ ENNReal.ofReal K * length A γ := by
  let := A.metric
  unfold length
  rw [pathELength_eq_lintegral_mfderiv_Ioo,pathELength_eq_lintegral_mfderiv_Ioo,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hd := (h.regular.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp_apply t ((A.spatial s).mdifferentiable (by decide) (γ t)) hd,
    ← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hc.1]
  exact ENNReal.ofReal_le_ofReal (hc.2 _ _ (h.direction t ht))

/-- Endpoint distance.
Bound the distance by the contracted length. -/
theorem Tangent.distance (h : Tangent L γ) (hc : Plante.Contracts A L s K)
    (hd : 0 ≤ D) (hl : length A γ ≤ ENNReal.ofReal D) :
    dist (A.act s (γ 0)) (A.act s (γ 1)) ≤ K * D := by
  let := A.metric
  have hg := ((A.spatial s).of_le (by decide : (1:WithTop ℕ∞) ≤ 3)).comp_contMDiffOn h.regular
  have hh : edist (A.act s (γ 0)) (A.act s (γ 1)) ≤ length A (A.act s ∘ γ) := by
    rw [A.distance.out]
    exact riemannianEDist_le_pathELength hg rfl rfl zero_le_one
  rw [edist_dist] at hh
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.1 hd)).mp
  rw [ENNReal.ofReal_mul hc.1]
  exact hh.trans ((h.contract hc).trans (mul_le_mul_right hl _))

end Flows.Anosov.Passage

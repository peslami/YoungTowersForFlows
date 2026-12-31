module

public import Flows.Anosov.Geometry.HeightsScale

/-! # Length under a differentiable map -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.Heights
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M N E : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace N] [ChartedSpace E N]
    [RiemannianBundle (fun y : N => TangentSpace 𝓘(ℝ,E) y)]
    [hd : IsRiemannianManifold 𝓘(ℝ,E) N]
local notation "J" => 𝓘(ℝ, E)

set_option backward.isDefEq.respectTransparency false in
/-- Length comparison.
Integrate the pointwise derivative bound along the curve. -/
theorem compare {f : M → N} {γ : ℝ → M} {C : ℝ} (hC : 0 ≤ C)
    (hg : ContMDiffOn I₁ I₃ 1 γ (Icc 0 1))
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ContMDiffAt I₃ J 1 f (γ t))
    (hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ v : TangentSpace I₃ (γ t),
      ‖mfderiv I₃ J f (γ t) v‖ ≤ C * A.len (γ t) v) :
    letI := A.metric
    edist (f (γ 0)) (f (γ 1)) ≤ ENNReal.ofReal C * pathELength I₃ γ 0 1 := by
  let := A.metric
  rw [hd.out]
  have h : ContMDiffOn I₁ J 1 (f ∘ γ) (Icc 0 1) :=
    fun t ht => (hf t ht).comp_contMDiffWithinAt t (hg t ht)
  apply (riemannianEDist_le_pathELength h rfl rfl zero_le_one).trans
  rw [pathELength_eq_lintegral_mfderiv_Ioo,pathELength_eq_lintegral_mfderiv_Ioo,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  have hx := Ioo_subset_Icc_self ht
  have hm := (hg.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp_apply t ((hf t hx).mdifferentiableAt one_ne_zero) hm,
    ← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hn t hx _)

end Flows.Anosov.Flow.Heights

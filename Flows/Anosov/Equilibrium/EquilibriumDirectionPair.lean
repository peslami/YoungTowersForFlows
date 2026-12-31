module

public import Flows.Anosov.Equilibrium.EquilibriumAdaptedDirection
public import Flows.Anosov.Geometry.CurveHolder

/-! # Hölder tangent estimates -/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Normal
open Charts
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {F g : E → E} {α η C : ℝ}

/-- Tangent pair.
Estimate the derivative acting on a varying vector. -/
theorem direction_pair (hF : HolderDerivative η F x) (hα : 0 ≤ α) (he : α ≤ η) (hη : η ≤ 1)
    (hg : ContinuousAt g x)
    (h : ∀ᶠ u : E × E in 𝓝 (x,x), ‖g u.1-g u.2‖ ≤ C * ‖u.1-u.2‖^α) :
    let w := fun z => (F z,fderiv ℝ F z (g z))
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ u : E × E in 𝓝 (x,x),
      ‖w u.1-w u.2‖ ≤ B * ‖u.1-u.2‖^α := by
  intro w
  obtain ⟨L,hL,hl⟩ := hF.pair
  obtain ⟨K,hK,hk⟩ := hF.local_bound
  obtain ⟨D,hD,hd⟩ := hF.2
  have hg' := hg.norm.eventually (ge_mem_nhds (show ‖g x‖ < ‖g x‖+1 by linarith))
  refine ⟨max L (K*C + D*(‖g x‖+1)),le_max_of_le_left hL,?_⟩
  filter_upwards [h,hl,hd,HolderDerivative.short_pairs x,continuousAt_fst.eventually hk,
    continuousAt_snd.eventually hg'] with u hu hu' hd' hs hk' hg''
  let r := ‖u.1-u.2‖
  have hr : 0 ≤ r := norm_nonneg _
  have h₁ : r ≤ r^α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hr hs hα (he.trans hη)
  have h₂ := Real.rpow_le_rpow_of_exponent_ge' hr hs hα he
  rw [Prod.norm_def,max_mul_of_nonneg _ _ (Real.rpow_nonneg hr α)]
  apply max_le_max
  · exact hu'.trans (mul_le_mul_of_nonneg_left h₁ hL)
  let T := fderiv ℝ F u.1
  let S := fderiv ℝ F u.2
  change ‖T (g u.1)-S (g u.2)‖ ≤ _
  rw [show T (g u.1)-S (g u.2) = T (g u.1-g u.2) + (T-S) (g u.2) by
    rw [map_sub,sub_apply]; abel]
  apply (norm_add_le _ _).trans
  have ht := (T.le_opNorm (g u.1-g u.2)).trans (mul_le_mul hk'.2 hu (norm_nonneg _) hK)
  have hts : ‖T-S‖ ≤ D*r^α := hd'.trans (mul_le_mul_of_nonneg_left h₂ hD)
  have hst := ((T-S).le_opNorm (g u.2)).trans
    (mul_le_mul hts hg'' (norm_nonneg _) (by positivity))
  exact (add_le_add ht hst).trans_eq (by dsimp [r]; ring)

/-- Scalar pair.
Compose the tangent estimate with a differentiable scalar function. -/
theorem scalar_pair {R : E × E → ℝ} (hF : HolderDerivative η F x)
    (hα : 0 ≤ α) (he : α ≤ η) (hη : η ≤ 1) (hg : ContinuousAt g x)
    (h : ∀ᶠ u : E × E in 𝓝 (x,x), ‖g u.1-g u.2‖ ≤ C * ‖u.1-u.2‖^α)
    (hR : ContDiffAt ℝ 1 R (F x,fderiv ℝ F x (g x))) :
    let w := fun z => (F z,fderiv ℝ F z (g z))
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ u : E × E in 𝓝 (x,x),
      |R (w u.1)-R (w u.2)| ≤ B * ‖u.1-u.2‖^α := by
  intro w
  obtain ⟨K,hK,hk⟩ := direction_pair hF hα he hη hg h
  obtain ⟨L,V,hV,hl⟩ := bounded_lipschitz hR
  have hL := (norm_nonneg _).trans (hl _ (mem_of_mem_nhds hV)).1
  have hw : ContinuousAt w x := hF.1.continuousAt.prodMk
    ((hF.1.continuousAt_fderiv one_ne_zero).clm_apply hg)
  refine ⟨L*K,mul_nonneg hL hK,?_⟩
  filter_upwards [hk,continuousAt_fst (hw hV),continuousAt_snd (hw hV)] with u hu hx hy
  rw [← Real.norm_eq_abs,mul_assoc]
  exact ((hl _ hx).2 _ hy).trans (mul_le_mul_of_nonneg_left hu hL)

end Flows.Anosov.Flow.Normal

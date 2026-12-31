module

public import Flows.Anosov.Passages.PassageComposition

/-! # Hölder regularity in the mixed chain rule -/

@[expose] public section
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage.Mixed
open Charts
variable {p : ℝ × ℝ} {u v f k l : ℝ × ℝ → ℝ} {η : ℝ}

/-- Local equality.
Restrict the original estimate to the neighborhood of agreement. -/
theorem Local.congr (h : Local η u p) (he : v =ᶠ[𝓝 p] u) : Local η v p := by
  obtain ⟨C,hC,hb⟩ := h.2
  refine ⟨h.1.congr he.symm,C,hC,?_⟩
  filter_upwards [hb,continuousAt_fst he,continuousAt_snd he] with z hz h₁ h₂
  rwa [h₁,h₂]

/-- Evaluation on a variable vector.
Combine products of Hölder coordinate functions. -/
theorem Local.applied {F : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)}
    (hF : ∀ w, Local η (fun z => F z w) p) (hu : Local η u p) (hv : Local η v p) :
    Local η (fun z => F z (u z,v z)) p := by
  apply ((hu.mul (hF (1,0))).add (hv.mul (hF (0,1)))).congr
  refine Eventually.of_forall fun z => ?_
  change F z (u z,v z) = _
  rw [show (u z,v z) = u z • ((1,0) : ℝ × ℝ) + v z • ((0,1) : ℝ × ℝ) by
    simp [Prod.smul_mk,Prod.mk_add_mk]]
  simp only [map_add,map_smul,smul_eq_mul]

/-- Evaluation on fixed vectors.
Apply the operator norm estimate to two fixed arguments. -/
theorem Local.evaluation {F : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)}
    (hF : HolderDerivative η F p) (w t : ℝ × ℝ) :
    Local η (fun z => fderiv ℝ F z w t) p := by
  obtain ⟨C,hC,h⟩ := hF.2
  refine ⟨((hF.1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).clm_apply
    continuousAt_const,C*‖w‖*‖t‖,by positivity,?_⟩
  filter_upwards [h] with z hz
  rw [← Real.norm_eq_abs,mul_right_comm,mul_right_comm C]
  let A := fderiv ℝ F z.1 - fderiv ℝ F z.2
  exact ((A w).le_opNorm t).trans (mul_le_mul_of_nonneg_right
    ((A.le_opNorm w).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))) (norm_nonneg _))

/-- Regularity in the chain rule.
Use the estimates on the original coordinates and the outer derivatives. -/
theorem Local.chain_rule (hu : HolderDerivative η u p) (hv : HolderDerivative η v p)
    (hk : Local η k p) (hl : Local η l p)
    (hf : HolderDerivative η (fderiv ℝ f) (u p,v p)) (he : 0 ≤ η) (he' : η ≤ 1) :
    Local η (chain f u v k l) p := by
  let U := fun z => (u z,v z)
  let F := fderiv ℝ f ∘ U
  have hF : HolderDerivative η F p := hf.comp (f := U) (hu.prodMk hv) he
  have h₁ : Local η (dy u) p := Local.directional hu _
  have h₂ : Local η (dy v) p := Local.directional hv _
  have h₃ := Local.applied (F := fun z => fderiv ℝ F z (1,0))
    (Local.evaluation hF _) h₁ h₂
  have h₄ := Local.applied (F := F)
    (fun w => Local.of_one (hF.1.clm_apply contDiffAt_const) he he') hk hl
  apply (h₃.add h₄).congr
  filter_upwards [hu.1.eventually (by simp),hv.1.eventually (by simp),
    (hu.1.prodMk hv.1).continuousAt.eventually (hf.1.eventually (by simp))] with z hz hw hf
  have hd := ((hz.differentiableAt one_ne_zero).hasFDerivAt.prodMk
    (hw.differentiableAt one_ne_zero).hasFDerivAt)
  have hg := ((hf.differentiableAt one_ne_zero).hasFDerivAt.comp z hd).fderiv
  unfold F U
  rw [hg]
  rfl

/-- Composition for a pair of transverse slopes.
Use the two mixed derivative identities and the regularity of the chain formula. -/
theorem Slopes.compose {a b : ℝ × ℝ → ℝ} (h : Slopes u v a b p.1 p.2)
    (hu : HolderDerivative η u p) (hv : HolderDerivative η v p)
    (ha : HolderDerivative η a p) (hb : HolderDerivative η b p)
    (he : 0 ≤ η) (he' : η ≤ 1)
    (hf : ContDiffAt ℝ 2 f (u p,v p))
    (hf' : HolderDerivative η (fderiv ℝ f) (u p,v p)) :
    ∃ K, Both (fun z => f (u z,v z)) K p ∧ Local η K p := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.both_regular hu hv ha hb he he'
  exact ⟨_,h₁.comp h₃ hu.1 hv.1 hf,Local.chain_rule hu hv h₂ h₄ hf' he he'⟩

/-- Third-order outer map.
Use local Hölder control of the outer second differential. -/
theorem Slopes.compose_three {a b : ℝ × ℝ → ℝ} (h : Slopes u v a b p.1 p.2)
    (hu : HolderDerivative η u p) (hv : HolderDerivative η v p)
    (ha : HolderDerivative η a p) (hb : HolderDerivative η b p)
    (he : 0 ≤ η) (he' : η ≤ 1) (hf : ContDiffAt ℝ 3 f (u p,v p)) :
    ∃ K, Both (fun z => f (u z,v z)) K p ∧ Local η K p :=
  h.compose hu hv ha hb he he' (hf.of_le (by norm_num))
    (HolderDerivative.of_two he he' (hf.fderiv_right (by norm_num)))

end Flows.Anosov.Passage.Mixed

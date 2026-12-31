module

public import Flows.Anosov.Passages.PassageLiftedFlow

/-! # A Hölder estimate for the second derivative -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Charts
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {η : ℝ} {x : E}

/-- Hölder second derivative.
Require local second differentiability with a Hölder derivative of the differential. -/
def HolderSecond (η : ℝ) (f : E → F) (x : E) :=
  ContDiffAt ℝ 2 f x ∧ HolderDerivative η (fderiv ℝ f) x

/-- Criterion using a derivative field.
Identify the given derivative with the differential near the point. -/
theorem HolderSecond.of_derivative {f : E → F} {D : E → E →L[ℝ] F}
    (hD : HolderDerivative η D x) (hd : ∀ᶠ y in 𝓝 x, HasFDerivAt f (D y) y) :
    HolderSecond η f x := by
  refine ⟨?_,hD.congr (hd.mono fun _ hy => hy.fderiv)⟩
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
  exact ⟨D,⟨_,hd,fun _ h => h⟩,hD.1⟩

section
open LocalFlow
variable {T K : ℝ} {U V : Set E} {f : E → E} {g : E → ℝ → E}
    {W : E → ℝ → E →L[ℝ] E} [CompleteSpace E]

/-- Regularity of the spatial differential.
Start the variational system at the identity map. -/
theorem LocalFlow.Tube.regular_linearized (h : Tube f g U V T K η)
    (hw : Linearized f g U T W) (hx : x ∈ U)
    (hf : ContDiffAt ℝ 3 f x) (he' : η ≤ 1) :
    HolderDerivative η (Function.uncurry W) (x,0) := by
  let I := ContinuousLinearMap.id ℝ E
  let P := fun z : E × ℝ => ((z.1,I),z.2)
  have hP : ContDiffAt ℝ 2 P (x,0) :=
    (contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd
  have ht := (h.variation hw hx I).regular
    (HolderDerivative.of_two h.exponent.le he' (variation_smooth hf I)) h.exponent he'
  have hr := ht.comp (f := P) (HolderDerivative.of_two h.exponent.le he' hP) h.exponent.le
  have hs : ContDiffAt ℝ 2 Prod.snd (Function.uncurry (lifted g W) (P (x,0))) :=
    contDiffAt_snd
  exact (HolderDerivative.of_two h.exponent.le he' hs).comp
    (f := Function.uncurry (lifted g W) ∘ P) hr h.exponent.le

/-- Second derivative of the local flow.
Use the linearized family and the velocity for the two parts of the derivative. -/
theorem LocalFlow.IntegralCurves.second (hg : IntegralCurves f g x)
    (hf : ContDiffAt ℝ 3 f x) (he : 0 < η) (he' : η ≤ 1) :
    HolderSecond η (Function.uncurry g) (x,0) := by
  have hf' := HolderDerivative.of_two he.le he' (hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
  obtain ⟨U,V,T,K,hx,h⟩ := hg.tube hf' he
  obtain ⟨W,hw⟩ := h.linearize
  have hW := h.regular_linearized hw hx hf he'
  have h₁ : HolderDerivative η f (Function.uncurry g (x,0)) := by
    change HolderDerivative η f (g x 0)
    rwa [h.start x hx]
  have h₂ := h₁.comp (f := Function.uncurry g) (hg.regular hf' he he') he.le
  let J := fun p : (E →L[ℝ] E) × E => total p.1 p.2
  have hJ : ContDiffAt ℝ 2 J (W x 0,f (g x 0)) :=
    (contDiffAt_fst.clm_comp contDiffAt_const).add (contDiffAt_const.smulRight contDiffAt_snd)
  let R := fun z : E × ℝ => (W z.1 z.2,f (g z.1 z.2))
  apply HolderSecond.of_derivative ((HolderDerivative.of_two he.le he' hJ).comp (f := R)
    (hW.prodMk h₂) he.le)
  filter_upwards [continuousAt_fst (h.openU.mem_nhds hx),
    continuousAt_snd (isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-T) T from
      ⟨neg_neg_of_pos h.time,h.time⟩))] with z hz ht
  exact h.joint hw hz ht

end
end Flows.Anosov.Charts

module

public import Flows.Anosov.Passages.PassageSecondFlow

/-! # Calculus rules for the second derivative -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Charts.HolderSecond
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {η : ℝ} {x : E} {y : F} {f : E → F}

/-- Third-order regularity.
Use local regularity of the derivative of a map of class C³. -/
theorem of_three (hf : ContDiffAt ℝ 3 f x) (he : 0 ≤ η) (he' : η ≤ 1) :
    HolderSecond η f x :=
  ⟨hf.of_le (by norm_num),HolderDerivative.of_two he he' (hf.fderiv_right (by norm_num))⟩

/-- Local agreement.
Transfer the regularity through equality near the point. -/
theorem congr {g : E → F} (hf : HolderSecond η f x) (h : g =ᶠ[𝓝 x] f) :
    HolderSecond η g x :=
  ⟨hf.1.congr_of_eventuallyEq h,hf.2.congr (h.eventually_nhds.mono fun _ hz =>
    Filter.EventuallyEq.fderiv_eq hz)⟩

/-- Composition.
Use the chain rule for the differential and the product estimate. -/
theorem comp {g : F → G} (hg : HolderSecond η g (f x)) (hf : HolderSecond η f x)
    (he : 0 ≤ η) (he' : η ≤ 1) : HolderSecond η (g ∘ f) x := by
  have hd := hg.2.comp (HolderDerivative.of_two he he' hf.1) he
  let P := fun z => (fderiv ℝ g (f z),fderiv ℝ f z)
  let J := fun z : (F →L[ℝ] G) × (E →L[ℝ] F) => z.1.comp z.2
  have hJ : ContDiffAt ℝ 2 J (P x) := contDiffAt_fst.clm_comp contDiffAt_snd
  apply of_derivative ((HolderDerivative.of_two he he' hJ).comp (f := P) (hd.prodMk hf.2) he)
  filter_upwards [hf.1.eventually (by simp),hf.1.continuousAt.eventually
    (hg.1.eventually (by simp))] with z hz hw
  exact (hw.differentiableAt (by norm_num)).hasFDerivAt.comp z
    (hz.differentiableAt (by norm_num)).hasFDerivAt

/-- Local inverse.
Express the derivative by inversion of the original differential. -/
theorem inverse [CompleteSpace E] {g : F → E}
    (hf : HolderSecond η f (g y)) (hg : ContDiffAt ℝ 1 g y)
    (he : 0 ≤ η) (he' : η ≤ 1)
    (hL : g ∘ f =ᶠ[𝓝 (g y)] id) (hR : f ∘ g =ᶠ[𝓝 y] id) :
    HolderSecond η g y := by
  have hG := (HolderDerivative.of_two he he' hf.1).inverse hg he hL hR
  let P := fderiv ℝ f ∘ g
  have hd : ∀ᶠ z in 𝓝 y, (P z).IsInvertible ∧ HasFDerivAt g (P z).inverse z := by
    filter_upwards [hg.eventually (by simp),hg.continuousAt.eventually
      (hf.1.eventually (by simp)),hg.continuousAt.eventually hL.eventually_nhds,
      hR.eventually_nhds] with z hz hw hl hr
    have h₁ := (hz.differentiableAt one_ne_zero).hasFDerivAt
    have h₂ := (hw.differentiableAt (by norm_num)).hasFDerivAt
    have h₃ : (P z).comp (fderiv ℝ g z) = ContinuousLinearMap.id ℝ F :=
      (h₂.comp z h₁).unique ((hasFDerivAt_id _).congr_of_eventuallyEq hr)
    have h₄ : (fderiv ℝ g z).comp (P z) = ContinuousLinearMap.id ℝ E := by
      have h₅ : HasFDerivAt g (fderiv ℝ g z) (f (g z)) := by
        rw [show f (g z) = z from hr.self_of_nhds]
        exact h₁
      exact (h₅.comp (g z) h₂).unique ((hasFDerivAt_id _).congr_of_eventuallyEq hl)
    refine ⟨.of_inverse h₃ h₄,?_⟩
    rw [ContinuousLinearMap.inverse_eq h₃ h₄]
    exact h₁
  have hi : ContDiffAt ℝ 2 ContinuousLinearMap.inverse (P y) :=
    hd.self_of_nhds.1.contDiffAt_map_inverse
  exact of_derivative ((HolderDerivative.of_two he he' hi).comp (f := P)
    (hf.2.comp hG he) he) (hd.mono fun _ hz => hz.2)

end Flows.Anosov.Charts.HolderSecond

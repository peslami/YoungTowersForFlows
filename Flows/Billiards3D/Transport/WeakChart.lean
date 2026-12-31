import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Flows.Billiards3D.Rotation.RotationArea
import Flows.Billiards3D.Transport.WeakDivergence

/-! # Transporting compactly supported tests between planar charts -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
variable {U : Set E2} {ψ : E2 → E2} {x : E2} {f : E2 → ℝ}

/-- Planar coordinate change on an open set. -/
structure Change (U : Set E2) (ψ : E2 → E2) : Prop where
  domain : IsOpen U
  smooth : ∀ x ∈ U, ContDiffAt ℝ 1 ψ x
  injective : InjOn ψ U
  regular : ∀ x ∈ U, (fderiv ℝ ψ x).det ≠ 0

/-- Inverse near an image point. -/
theorem Change.inverse (h : Change U ψ) (hx : x ∈ U) :
    ∃ g : E2 → E2, ContDiffAt ℝ 1 g (ψ x) ∧
      ∀ᶠ y in 𝓝 (ψ x), g y ∈ U ∧ ψ (g y) = y := by
  let e := (fderiv ℝ ψ x).toContinuousLinearEquivOfDetNeZero (h.regular x hx)
  have hs := h.smooth x hx
  have hd : HasFDerivAt ψ e.toContinuousLinearMap x :=
    (hs.differentiableAt one_ne_zero).hasFDerivAt
  have he := hs.to_localInverse hd one_ne_zero
  refine ⟨_,he,?_⟩
  have hu := he.continuousAt (h.domain.mem_nhds
    (show hs.localInverse hd one_ne_zero (ψ x) ∈ U by
      rwa [hs.localInverse_apply_image hd one_ne_zero]))
  exact Eventually.and hu (hs.hasStrictFDerivAt hd one_ne_zero).eventually_right_inverse

/-- Openness of the image. -/
theorem Change.image_open (h : Change U ψ) : IsOpen (ψ '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨g,_,hg⟩ := h.inverse hx
  exact hg.mono fun y hy => ⟨g y,hy.1,hy.2⟩

/-- Pushforward of a compactly supported test.
Extend by zero outside the image. The support stays inside the open chart. -/
theorem Change.push_test (h : Change U ψ) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hu : tsupport f ⊆ U) :
    ∃ g : E2 → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ tsupport g ⊆ ψ '' U ∧
      ∀ x ∈ U, g (ψ x) = f x := by
  let g := (ψ '' U).indicator (f ∘ Function.invFunOn ψ U)
  have he (x : E2) (hx : x ∈ U) : g (ψ x) = f x := by
    unfold g
    rw [indicator_of_mem (mem_image_of_mem ψ hx),
      Function.comp_apply,h.injective.leftInvOn_invFunOn hx]
  have hk := hc.image_of_continuousOn
    (show ContinuousOn ψ (tsupport f) from fun y hy =>
      (h.smooth y (hu hy)).continuousAt.continuousWithinAt)
  have hs : tsupport g ⊆ ψ '' tsupport f := by
    refine closure_minimal (fun y hy => ?_) hk.isClosed
    obtain ⟨x,hx,rfl⟩ := show y ∈ ψ '' U from support_indicator_subset hy
    exact ⟨x,subset_closure (show f x ≠ 0 by rw [← he x hx];exact hy),rfl⟩
  refine ⟨g,contDiff_iff_contDiffAt.mpr ?_,hk.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (image_mono hu),he⟩
  intro y
  by_cases hy : y ∈ ψ '' U
  · obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨v,hv,hw⟩ := h.inverse hx
    refine ((hf.contDiffAt).comp _ hv).congr_of_eventuallyEq ?_
    filter_upwards [hw] with y hy
    exact (congrArg g hy.2.symm).trans (he _ hy.1)
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (image_mono hu (hs h))))

end Flows.Billiards3D.Front.Rotation

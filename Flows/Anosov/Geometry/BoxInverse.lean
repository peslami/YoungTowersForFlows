module

public import Flows.Anosov.Geometry.Adapted
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Inverting three independent labels -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Labels
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
  {p : M} {f : M → Coordinates}

/-- Rank in a local chart.
Express surjectivity of the differential in model coordinates. -/
theorem rank (hf : ContMDiffAt I₃ Iᶜ 1 f p)
    (hr : Function.Surjective (mfderiv I₃ Iᶜ f p)) :
    Function.Surjective (fderiv ℝ (f ∘ (chartAt Space p).symm) (chartAt Space p p)) := by
  rw [mfderiv,ite_eq_left (hf.mdifferentiableAt one_ne_zero)] at hr
  simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ] at hr
  exact hr

/-- Local inverse for the labels.
Use equality of dimensions to turn the surjection into a linear equivalence. -/
theorem inverse [IsManifold I₃ 1 M] (hf : ContMDiffAt I₃ Iᶜ 1 f p)
    (hr : Function.Surjective (mfderiv I₃ Iᶜ f p)) :
    ∃ b : Chart M, p ∈ b.source ∧ b =ᶠ[𝓝 p] f ∧ ∀ᶠ z in 𝓝 (f p), ContMDiffAt Iᶜ I₃ 1 b.symm z := by
  let c := chartAt Space p
  let F := f ∘ c.symm
  have hp : p ∈ c.source := mem_chart_source _ _
  have hc := contMDiffAt_iff_source.mp hf
  simp only [modelWithCornersSelf_coe,range_id,contMDiffWithinAt_univ] at hc
  have h : ContDiffAt ℝ 1 F (c p) := hc.contDiffAt
  let L := (fderiv ℝ F (c p)).toLinearMap
  have hdim : Module.finrank ℝ Space = Module.finrank ℝ Coordinates := by
    simp [Space,Coordinates,Module.finrank_prod]
  have hs : Function.Surjective L := rank hf hr
  have hi : Function.Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs
  let E := (LinearEquiv.ofBijective L ⟨hi,hs⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt F E.toContinuousLinearMap (c p) :=
    (h.differentiableAt one_ne_zero).hasFDerivAt
  let e := h.toOpenPartialHomeomorph F hd one_ne_zero
  refine ⟨c.trans e,⟨hp,h.mem_toOpenPartialHomeomorph_source hd one_ne_zero⟩,?_,?_⟩
  · filter_upwards [c.open_source.mem_nhds hp] with x hx
    exact congrArg f (c.left_inv hx)
  · have he : ContMDiffAt Iᶜ I₃ 1 e.symm (F (c p)) := (h.to_localInverse hd one_ne_zero).contMDiffAt
    have h₁ : F (c p) = f p := congrArg f (c.left_inv hp)
    rw [← h₁]
    have h₂ : e.symm (F (c p)) = c p := h.localInverse_apply_image hd one_ne_zero
    have ht : e.symm (F (c p)) ∈ c.target := h₂.symm ▸ c.map_source hp
    filter_upwards [he.continuousAt (c.open_target.mem_nhds ht),
      (h.to_localInverse hd one_ne_zero).eventually (by decide)] with z hz hz'
    have h₃ : ContMDiffAt I₃ I₃ 1 c.symm (e.symm z) :=
      (contMDiffOn_chart_symm (I := I₃)).contMDiffAt (c.open_target.mem_nhds hz)
    exact h₃.comp _ hz'.contMDiffAt

end Flows.Anosov.Flow.Labels

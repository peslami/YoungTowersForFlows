module

public import Flows.Anosov.Orientation.OrientationTangent

/-! # Smoothness of the lifted metric -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Orientation.Sheet
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Lin" => Space →L[ℝ] Space →L[ℝ] ℝ
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M]

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates of lifted vectors.
Compare lifted and base trivializations. -/
theorem in_chart [IsManifold I₃ ∞ M] {x y : Sheet M} (h : y ∈ (chartAt Space x).source)
    (g : TangentSpace I₃ y.base →L[ℝ] TangentSpace I₃ y.base →L[ℝ] ℝ) :
    (trivializationAt Lin
      (fun z : Sheet M => TangentSpace I₃ z →L[ℝ] TangentSpace I₃ z →L[ℝ] ℝ) x
        ⟨y,g⟩).2 =
    (trivializationAt Lin
      (fun z : M => TangentSpace I₃ z →L[ℝ] TangentSpace I₃ z →L[ℝ] ℝ) x.base
        ⟨y.base,g⟩).2 := by
  have h' : y.base ∈ (chartAt Space x.base).source := h.1
  have hm : y ∈ (trivializationAt Space (TangentSpace I₃) x).baseSet := h
  have hn : y.base ∈ (trivializationAt Space (TangentSpace I₃) x.base).baseSet := h'
  ext u v
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hm hm (by simp),inCoordinates_apply_eq₂ hn hn (by simp)]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hm,← Trivialization.symmL_apply (R := ℝ) _ hm,
    ← Trivialization.symmL_apply (R := ℝ) _ hn,← Trivialization.symmL_apply (R := ℝ) _ hn,
    TangentBundle.symmL_trivializationAt_eq_core h,
    TangentBundle.symmL_trivializationAt_eq_core h']
  simp
  rfl

variable [IsManifold I₃ ∞ M] [g : RiemannianBundle (fun x : M => TangentSpace I₃ x)]
    [h : IsContMDiffRiemannianBundle I₃ ∞ Space (fun x : M => TangentSpace I₃ x)]

set_option backward.isDefEq.respectTransparency false in
/-- Smooth Riemannian structure.
Lift the local description of the inner product from the base. -/
instance regular : IsContMDiffRiemannianBundle I₃ ∞ Space
    (fun x : Sheet M => TangentSpace I₃ x) where
  exists_contMDiff := by
    obtain ⟨f,hf,he⟩ := h.exists_contMDiff
    refine ⟨fun x => f x.base,fun x => ?_,fun x => he x.base⟩
    rw [contMDiffAt_section_iff]
    have hu := (contMDiffAt_section_iff x.base).mp (hf x.base)
    apply (hu.comp x (regular_base x)).congr_of_eventuallyEq
    filter_upwards [(chartAt Space x).open_source.mem_nhds (mem_chart_source _ _)] with y hy
    exact in_chart hy (f y.base)

end Flows.Anosov.Orientation.Sheet

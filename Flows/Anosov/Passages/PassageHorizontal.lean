module

public import Flows.Anosov.Passages.PassageLipschitz

/-! # Metric bounds for horizontal coordinates -/

@[expose] public section
open Set Filter Metric Manifold Bundle
noncomputable section
namespace Flows.Anosov.Passage.Box
open Flow
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Common Lipschitz constant.
Apply the scalar estimate to each label and take maxima over the finite atlas. -/
theorem horizontal (s : Finset (Box A)) (hn : s.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W ∈ s, ∀ p ∈ W.outerBox, ∀ q ∈ W.outerBox,
      dist (W.b p).1.1 (W.b q).1.1 ≤ C*dist p q ∧
      dist (W.b p).1.2 (W.b q).1.2 ≤ C*dist p q := by
  have h₁ : ContMDiff Iᶜ I₁ 1 (fun z : Coordinates => z.1.1) :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  have h₂ : ContMDiff Iᶜ I₁ 1 (fun z : Coordinates => z.1.2) :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  choose c hc h using fun W : Box A => W.scalar (h₁.comp_contMDiffOn W.adapted.2.1)
  choose d hd k using fun W : Box A => W.scalar (h₂.comp_contMDiffOn W.adapted.2.1)
  obtain ⟨U,_,hu⟩ := Finset.exists_max_image s c hn
  obtain ⟨V,_,hv⟩ := Finset.exists_max_image s d hn
  refine ⟨max (c U) (d V),(hc U).trans (le_max_left _ _),?_⟩
  intro W hw p hp q hq
  exact ⟨(h W p hp q hq).trans (mul_le_mul_of_nonneg_right
    ((hu W hw).trans (le_max_left _ _)) dist_nonneg),
    (k W p hp q hq).trans (mul_le_mul_of_nonneg_right
    ((hv W hw).trans (le_max_right _ _)) dist_nonneg)⟩

end Flows.Anosov.Passage.Box

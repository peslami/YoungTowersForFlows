module

public import Flows.Anosov.Passages.PassageArcs
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! # Scalar estimates on a closed outer box -/

@[expose] public section
open Set Filter Metric Manifold Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage.Box
open Flow Heights
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} (W : Box A)

/-- Compactness of the outer box.
Use the closed coordinate ball inside the chart target. -/
theorem compact_outer : IsCompact W.outerBox := by
  have he : W.outerBox = W.b.symm '' closedBall 0 (2*W.r) := by
    ext x
    constructor
    · exact fun h => ⟨W.b x,h.2,W.b.left_inv h.1⟩
    rintro ⟨z,hz,rfl⟩
    refine ⟨W.b.map_target (W.outer hz),?_⟩
    change W.b (W.b.symm z) ∈ closedBall 0 (2*W.r)
    rwa [W.b.right_inv (W.outer hz)]
  rw [he]
  exact (isCompact_closedBall _ _).image_of_continuousOn (W.b.symm.continuousOn.mono W.outer)

set_option backward.isDefEq.respectTransparency false in
/-- Scalar Lipschitz bound.
Combine local derivative bounds on a compact box. -/
theorem compact_scalar {b : Chart M} (A : Flow M) {D : Set M} (hc : IsCompact D)
    (hd : D ⊆ b.source) {f : M → ℝ} (hf : ContMDiffOn I₃ I₁ 1 f b.source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ D, ∀ q ∈ D, dist (f p) (f q) ≤ C*dist p q := by
  let := A.smooth
  suffices h : LocallyLipschitzOn D f by
    obtain ⟨C,hC⟩ := h.exists_lipschitzOnWith_of_compact hc
    exact ⟨C,C.2,fun _ hp _ hq => hC.dist_le_mul _ hp _ hq⟩
  intro p hp
  have hu : ∀ᶠ y in 𝓝 p, ContMDiffAt I₃ I₁ 1 f y := by
    filter_upwards [b.open_source.mem_nhds (hd hp)] with y hy
    exact hf.contMDiffAt (b.open_source.mem_nhds hy)
  let g := fun w : TangentBundle I₃ M => ‖mfderiv I₃ I₁ f w.1 w.2‖
  have hc : ContinuousAt g ⟨p,0⟩ := by
    have h := hu.self_of_nhds.continuousAt_tangentMap (by decide) (x₀ := ⟨p,0⟩)
    simp only [g,norm_tangentSpace_vectorSpace]
    exact ((tangentBundleModelSpaceHomeomorph I₁).continuous.continuousAt.comp h).snd.norm
  obtain ⟨K,hK,h⟩ := scale A p g
    (by intro y; simp [g]) (by
      intro y s hs v
      simp only [g,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hs]) hc
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (near A hK.le hu h)
  refine ⟨⟨2*K,by positivity⟩,ball p r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr),?_⟩
  exact LipschitzOnWith.of_dist_le_mul fun x hx y hy => @hs (x,y) (by
    rw [mem_ball,Prod.dist_eq]; exact max_lt hx hy)

/-- Scalar estimate on the outer box. -/
theorem scalar {f : M → ℝ} (hf : ContMDiffOn I₃ I₁ 1 f W.b.source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ W.outerBox, ∀ q ∈ W.outerBox, dist (f p) (f q) ≤ C*dist p q :=
  compact_scalar (b := W.b) A W.compact_outer (fun _ hx => hx.1) hf

end Flows.Anosov.Passage.Box

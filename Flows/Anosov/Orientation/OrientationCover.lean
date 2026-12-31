module

public import Flows.Anosov.Orientation.OrientationProjection

/-! # Separation and orientation on the double cover -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Orientation.Sheet
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M]
    {x y z : Sheet M}

/-- Hausdorff topology.
Separate distinct base points or the two opposite signs in one chart. -/
instance hausdorff : T2Space (Sheet M) where
  t2 := by
    intro x y h
    by_cases he : x.base = y.base
    · obtain rfl := ((fiber _ _).mp he).resolve_left h
      let U := y.project.source
      have hu : IsOpen U := y.project.open_source
      have hy : y ∈ U := mem_chart_source Space y
      refine ⟨opposite ⁻¹' U,U,hu.preimage opposite_cont,hu,?_,hy,?_⟩
      · change y.opposite.opposite ∈ U
        rwa [show y.opposite.opposite = y by exact Sheet.ext rfl (neg_neg _)]
      exact disjoint_left.mpr fun z h₁ h₂ => z.other (y.project.injOn h₁ h₂ rfl)
    obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := t2_separation he
    exact ⟨base ⁻¹' U,base ⁻¹' V,hu.preimage projection.continuous,
      hv.preimage projection.continuous,hx,hy,hd.preimage _⟩

/-- Covering map.
Use a proper local homeomorphism over the compact base. -/
theorem covering [CompactSpace M] : IsCoveringMap (base : Sheet M → M) :=
  isLocalHomeomorph_iff_isCoveringMap.mp projection

/-- Positive signed transitions.
Use agreement of transported orientations on the overlap. -/
theorem positive (hx : z ∈ (chartAt Space x).source)
    (hy : z ∈ (chartAt Space y).source) :
    0 < x.dir * y.dir * (fderiv ℝ ((chartAt Space y.base) ∘ (chartAt Space x.base).symm)
      (chartAt Space x.base z.base)).det := by
  have he := (overlap (x := x) (y := y) (z := z.base) hx.1 hy.1).mp
    (show x.above z.base ∈ y.patch.source by
      rw [show x.above z.base = z by exact Sheet.ext rfl hx.2.symm]
      exact hy)
  rw [← jac_formula,he,← mul_assoc,x.square,one_mul]
  rcases (nonzero (x := x.base) (y := y.base) (z := z.base) hx.1 hy.1).lt_or_gt with h|h
  · simp [change,sign,h.not_gt,h]
  simp [change,sign,h]

end Flows.Anosov.Orientation.Sheet

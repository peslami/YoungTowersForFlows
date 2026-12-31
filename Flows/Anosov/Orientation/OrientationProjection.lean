module

public import Flows.Anosov.Orientation.OrientationSmooth
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Maps.Proper.Basic

/-! # The orientation projection -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Orientation.Sheet
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M]
    {x y : Sheet M}

/-- Local projection.
Project a chosen orientation patch homeomorphically to the base. -/
def project (x : Sheet M) : OpenPartialHomeomorph (Sheet M) M where
  toFun := base
  invFun := x.above
  source := (chartAt Space x).source
  target := (chartAt Space x.base).source
  map_source' _ h := h.1
  map_target' _ h := ⟨h,rfl⟩
  left_inv' _ h := Sheet.ext rfl h.2.symm
  right_inv' _ _ := rfl
  open_source := (chartAt Space x).open_source
  open_target := (chartAt Space x.base).open_source
  continuousOn_toFun := by
    apply ((chartAt Space x.base).symm.continuousOn.comp
      (chartAt Space x).continuousOn (fun _ h => (chartAt Space x).map_source h)).congr
    intro y hy
    exact ((chartAt Space x.base).left_inv hy.1).symm
  continuousOn_invFun := by
    apply ((chartAt Space x).symm.continuousOn.comp
      (chartAt Space x.base).continuousOn (fun _ h => (chartAt Space x.base).map_source h)).congr
    intro z hz
    exact congrArg x.above ((chartAt Space x.base).left_inv hz).symm

/-- Local homeomorphism.
Use the patch through the given point. -/
theorem projection : IsLocalHomeomorph (base : Sheet M → M) :=
  fun x => ⟨x.project,mem_chart_source Space x,rfl⟩

/-- Continuity of local extension.
Use the inverse of the projection on a patch. -/
theorem lift_cont (x : Sheet M) {z : M} (hz : z ∈ (chartAt Space x.base).source) :
    ContinuousAt x.above z :=
  x.project.symm.continuousAt hz

/-- Continuity of orientation reversal.
Use local extensions of the opposite sign. -/
theorem opposite_cont : Continuous (opposite : Sheet M → Sheet M) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ((lift_cont x.opposite (z := x.base) (mem_chart_source _ _)).comp
    (projection.continuous.continuousAt (x := x))).congr
  filter_upwards [(chartAt Space x).open_source.mem_nhds (mem_chart_source _ _)] with y hy
  have h : y.dir = x.dir * change x.base y.base y.base := hy.2
  exact Sheet.ext rfl (by change -x.dir * _ = -y.dir; rw [h,neg_mul]; rfl)

omit [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M] in
/-- Distinct orientations.
A unit sign differs from its negative. -/
theorem other (x : Sheet M) : x.opposite ≠ x := by
  intro h
  have e : -x.dir = x.dir := congrArg dir h
  have hn : x.dir ≠ 0 := abs_pos.mp (x.abs_dir.symm ▸ zero_lt_one)
  exact hn (by linarith)

omit [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M] in
/-- Two points per fiber.
Classify the two signs of unit absolute value. -/
theorem fiber (x y : Sheet M) : x.base = y.base ↔ x = y ∨ x = y.opposite := by
  refine ⟨fun h => ?_,by rintro (rfl|rfl) <;> rfl⟩
  have he : x.dir^2 = y.dir^2 := by rw [sq,sq,x.square,y.square]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).imp (Sheet.ext h) (Sheet.ext h)

omit [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M] in
/-- Surjectivity.
Choose a positive orientation in the chart at each point. -/
theorem onto : Function.Surjective (base : Sheet M → M) :=
  fun z => ⟨⟨z,1,abs_one⟩,rfl⟩

/-- Properness of the projection.
Use closedness and compactness of the two-point fibers. -/
theorem proper : IsProperMap (base : Sheet M → M) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨projection.continuous,?_,?_⟩
  · intro s hs
    have h := (projection (M := M)).isOpenMap.isQuotientMap projection.continuous onto
    apply h.isClosed_preimage.mp
    have he : base ⁻¹' (base '' s) = s ∪ opposite ⁻¹' s := by
      ext x
      simp only [mem_preimage,mem_image,fiber,mem_union]
      exact ⟨by rintro ⟨y,hy,rfl|rfl⟩; exact .inl hy; exact .inr hy,
        by rintro (hx|hx); exact ⟨x,hx,.inl rfl⟩; exact ⟨x.opposite,hx,.inr rfl⟩⟩
    rw [he]
    exact hs.union (hs.preimage opposite_cont)
  · intro z
    obtain ⟨x,rfl⟩ := onto z
    have he : base ⁻¹' {x.base} = {x,x.opposite} := Set.ext fun y => fiber y x
    rw [he]
    exact (finite_singleton _).insert _ |>.isCompact

/-- Compact cover.
Apply properness over the compact base. -/
instance compact [CompactSpace M] : CompactSpace (Sheet M) :=
  ⟨by simpa using proper.isCompact_preimage (isCompact_univ (X := M))⟩

end Flows.Anosov.Orientation.Sheet

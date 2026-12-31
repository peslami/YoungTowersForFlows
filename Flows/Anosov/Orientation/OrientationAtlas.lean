module

public import Flows.Anosov.Orientation.OrientationSigns

/-! # Charts for the two orientations -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Orientation
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M]

/-- Point over the manifold.
Record the base point and its orientation relative to the chosen chart. -/
@[ext] structure Sheet (M : Type) where
  base : M
  dir : ℝ
  abs_dir : |dir| = 1

section
open Sheet
variable {x y : Sheet M} {z : M}

/-- Opposite orientation.
Reverse the sign above the same point. -/
def Sheet.opposite (x : Sheet M) : Sheet M := ⟨x.base,-x.dir,by rw [abs_neg,x.abs_dir]⟩

omit [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M] in
/-- Square of an orientation sign.
Use its unit absolute value. -/
theorem Sheet.square (x : Sheet M) : x.dir * x.dir = 1 := by
  rw [← sq,← sq_abs,x.abs_dir,one_pow]

/-- Local extension.
Transport the orientation with the determinant sign. -/
def Sheet.above (x : Sheet M) (z : M) : Sheet M :=
  ⟨z,x.dir * change x.base z z,by rw [abs_mul,x.abs_dir,one_mul]; exact sign_abs _⟩

/-- Local coordinates upstairs.
Use the base coordinates on a fixed orientation sheet. -/
def Sheet.patch (x : Sheet M) : PartialEquiv (Sheet M) Space where
  toFun y := chartAt Space x.base y.base
  invFun u := x.above ((chartAt Space x.base).symm u)
  source := {y | y.base ∈ (chartAt Space x.base).source ∧
    y.dir = x.dir * change x.base y.base y.base}
  target := (chartAt Space x.base).target
  map_source' y hy := (chartAt Space x.base).map_source hy.1
  map_target' u hu := ⟨(chartAt Space x.base).map_target hu,rfl⟩
  left_inv' y hy := by
    rw [(chartAt Space x.base).left_inv hy.1]
    exact Sheet.ext rfl hy.2.symm
  right_inv' u hu := (chartAt Space x.base).right_inv hu

/-- Membership at the center.
Use the identity transition sign. -/
theorem Sheet.mem (x : Sheet M) : x ∈ x.patch.source :=
  ⟨mem_chart_source _ _,by rw [change_refl (mem_chart_source _ _),mul_one]⟩

/-- Overlap criterion.
Compare the transported signs on two patches. -/
theorem Sheet.overlap (hx : z ∈ (chartAt Space x.base).source)
    (hy : z ∈ (chartAt Space y.base).source) :
    x.above z ∈ y.patch.source ↔ y.dir = x.dir * change x.base y.base z := by
  have hk := change_comp hx hy (mem_chart_source Space z)
  have hn : change y.base z z ≠ 0 := abs_pos.mp
    (show 0 < |sign _| from zero_lt_one.trans_eq (sign_abs _).symm)
  change (z ∈ (chartAt Space y.base).source ∧ x.dir * change x.base z z = y.dir * change y.base z z) ↔ _
  rw [hk,← mul_assoc,and_iff_right hy,mul_left_inj' hn,eq_comm]

/-- Openness of chart overlaps.
Use local constancy of the transition sign. -/
theorem Sheet.open_change (x y : Sheet M) : IsOpen (x.patch.symm.trans y.patch).source := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  let c := chartAt Space x.base
  have h₁ : u ∈ c.target := hu.1
  have h₂ : c.symm u ∈ (chartAt Space y.base).source := hu.2.1
  have he := (overlap (x := x) (y := y) (c.map_target h₁) h₂).mp hu.2
  have hc := c.symm.continuousAt h₁
  filter_upwards [c.open_target.mem_nhds h₁,hc ((chartAt Space y.base).open_source.mem_nhds h₂),
    hc.eventually (locally (c.map_target h₁) h₂)] with v hv hv' hv''
  exact ⟨hv,(overlap (c.map_target hv) hv').mpr (he.trans (congrArg _ hv'').symm)⟩

end
end Flows.Anosov.Orientation

module

public import Flows.Anosov.Plante.PlantePlaneDirection
public import Mathlib.Algebra.Field.Periodic

/-! # Exclusion of periods on either axis -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
open Plane
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {x y z : G.level 0}

section
open Axis

/-- Label of a scalar multiple.
Use the coordinate projection. -/
theorem Axis.label_smul (a : Axis) (t : ℝ) (u : E) :
    a.label (t • u) = t * a.label u := by
  cases a <;> rfl

/-- Span of one axis.
Express each vector on the axis as a multiple of a nonzero one. -/
theorem Axis.spans {a : Axis} {u v : E} (hv : a.label v = 0) (hn : v ≠ 0)
    (hu : a.label u = 0) : ∃ t : ℝ, u = t • v := by
  obtain ⟨r,hr,_⟩ := a.parallel hv
  obtain ⟨s,hs,_⟩ := a.parallel hu
  have h : r ≠ 0 := by
    rintro rfl
    exact hn (by rw [hr,zero_smul])
  exact ⟨s/r,by rw [hr,smul_smul,div_mul_cancel₀ _ h,hs]⟩

end

section
open Development
variable (D : G.Development) {a : Axis} {v : E}

/-- Local property near a compact image.
Use compactness to pass from parameter neighborhoods to an image neighborhood. -/
theorem Development.near_image {K : Set ℝ} {f : ℝ → G.level 0} {P : G.level 0 → Prop}
    (hK : IsCompact K) (hf : Continuous f)
    (h : ∀ t, f t = x → ∀ᶠ r in 𝓝 t, P (f r)) :
    ∀ᶠ y in 𝓝 x, y ∈ f '' K → P y := by
  let V := interior {t | P (f t)}
  have he : x ∉ f '' (K \ V) := by
    rintro ⟨t,⟨_,ht⟩,hx⟩
    exact ht (mem_interior_iff_mem_nhds.mpr (h t hx))
  have hc : IsClosed (f '' (K \ V)) :=
    ((hK.diff isOpen_interior).image hf).isClosed
  filter_upwards [hc.isOpen_compl.mem_nhds he] with y hy
  rintro ⟨t,ht,rfl⟩
  have hm : t ∈ V := by
    by_contra hn
    exact hy ⟨t,⟨ht,hn⟩,rfl⟩
  exact (show t ∈ {r | P (f r)} from interior_subset hm)

/-- Image of an axis with a period.
Use periodicity for compactness and the label equation for local plaque coincidence. -/
theorem Development.line (h : Function.Periodic D.π v) (hv : a.label v = 0) (hn : v ≠ 0) :
    let S := range (fun t : ℝ => D.π (t • v))
    IsCompact S ∧ ∀ x ∈ S, SingleAt a S x := by
  let f := fun t : ℝ => D.π (t • v)
  have hc : Continuous f := D.cont.comp (continuous_id.smul continuous_const)
  have hp : Function.Periodic f 1 := by
    intro t
    unfold f
    rw [add_smul,one_smul,h]
  have he := hp.image_Icc zero_lt_one 0
  refine ⟨he ▸ isCompact_Icc.image hc,?_⟩
  intro x hx
  obtain ⟨d,hd⟩ := G.transverse x
  refine ⟨d,hd,?_⟩
  have hr : ∀ᶠ y in 𝓝 x, y ∈ range f → a.label (d.chart x) = a.label (d.chart y) := by
    rw [← he]
    apply near_image isCompact_Icc hc
    intro t ht
    rw [← ht] at hd ⊢
    filter_upwards [(show Continuous (fun r : ℝ => r • v) from
      continuous_id.smul continuous_const).continuousAt.eventually (D.label a d hd)]
      with r hr
    exact hr.mpr (by simp only [Axis.label_smul,hv,mul_zero])
  obtain ⟨t,rfl⟩ := hx
  filter_upwards [hr,D.opened.image_mem_nhds (D.label a d hd)] with y hy hy'
  refine ⟨hy,?_⟩
  obtain ⟨u,hu,rfl⟩ := hy'
  intro hu'
  have hz := hu.mp hu'
  rw [Axis.label_smul,hv,mul_zero] at hz
  obtain ⟨r,hr⟩ := Axis.spans hv hn hz.symm
  exact ⟨r,congrArg D.π hr.symm⟩

/-- No nonzero axial period.
Apply the exclusion of compact sets locally equal to one plaque. -/
theorem Development.no_axis (h : Function.Periodic D.π v) (hv : a.label v = 0) : v = 0 := by
  by_contra hn
  obtain ⟨hk,hs⟩ := D.line h hv hn
  exact (range_nonempty _).ne_empty (no_compact hk hs)

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral

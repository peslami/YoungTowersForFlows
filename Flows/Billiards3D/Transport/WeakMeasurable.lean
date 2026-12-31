import Flows.Billiards3D.Transport.WeakDivergence

/-! # A measurable representative of the planar divergence -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
variable {U : Set E2} {Y : E2 × ℝ → E2} {x : E2} {b : ℝ}

/-- Planar divergence at a fixed tilt.
Use the same sequence of difference quotients for every label.
At points of differentiability the upper limits are limits. -/
def planeDiv (Y : E2 × ℝ → E2) (p : E2 × ℝ) : ℝ :=
  ∑ i : Fin 2, let v : E2 := EuclideanSpace.single i 1
    limsup (fun n : ℕ => let δ := 1/((n:ℝ)+1)
      δ⁻¹ * (⟪Y (p.1+δ • v,p.2),v⟫ - ⟪Y p,v⟫)) atTop

/-- Joint measurability. -/
theorem measurable_planeDiv (h : Measurable Y) : Measurable (planeDiv Y) := by
  unfold planeDiv
  apply Finset.measurable_fun_sum
  intro i _
  dsimp only
  apply Measurable.limsup
  intro n
  fun_prop

/-- Agreement at each differentiability point. -/
theorem planeDiv_eq (hd : DifferentiableAt ℝ (fun u => Y (u,b)) x) :
    planeDiv Y (x,b) = divergence (fun u => Y (u,b)) x := by
  unfold planeDiv divergence
  refine Finset.sum_congr rfl fun i _ => ?_
  let v : E2 := EuclideanSpace.single i 1
  let f := fun u => ⟪Y (u,b),v⟫
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  have ht : Tendsto δ atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall fun n => by
      change 1/((n:ℝ)+1) ≠ 0
      positivity⟩
  have h₁ : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h₂ : HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ) • v) := by
    rw [zero_smul,add_zero]
    exact (show DifferentiableAt ℝ f x from hd.inner ℝ (differentiableAt_const _)).hasFDerivAt
  have h₃ := ((h₂.comp_hasDerivAt 0 h₁).tendsto_slope_zero.comp ht).limsup_eq
  simp only [Function.comp_apply,zero_add,zero_smul,add_zero,smul_eq_mul] at h₃; exact h₃

/-- Differentiation on an open part of the plane. -/
theorem plane_diff_ae {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E2 → E} (ho : IsOpen U) (hl : LocallyLipschitzOn U f) :
    ∀ᵐ x ∂volume, x ∈ U → DifferentiableAt ℝ f x := by
  choose! C S hs hc using fun x (hx : x ∈ U) => hl hx
  have hi (x) (hx : x ∈ U) : interior (S x) ∈ 𝓝[U] x := by
    have hx' := hs x hx; rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hx)] at hx' ⊢
    exact interior_mem_nhds.mpr hx'
  obtain ⟨t,ht,hc',hu⟩ := TopologicalSpace.countable_cover_nhdsWithin hi
  have := hc'.to_subtype
  filter_upwards [ae_all_iff.mpr (fun y : t =>
    (hc y (ht y.property)).ae_differentiableWithinAt_of_mem (μ := volume))] with x hx hx'
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hu hx')
  exact (hx ⟨y,hy⟩ (interior_subset hxy)).differentiableAt
    (mem_interior_iff_mem_nhds.mp hxy)

/-- Agreement almost everywhere on a tilt slice.
The exceptional set may depend on the fixed tilt. -/
theorem planeDiv_ae (ho : IsOpen U) (hl : LocallyLipschitzOn U (fun u => Y (u,b))) :
    ∀ᵐ x ∂volume, x ∈ U → planeDiv Y (x,b) = divergence (fun u => Y (u,b)) x := by
  exact (plane_diff_ae ho hl).mono fun _ h hx => planeDiv_eq (h hx)

end Flows.Billiards3D.Front.Rotation

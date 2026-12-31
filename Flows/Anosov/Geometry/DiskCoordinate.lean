module

public import Flows.Anosov.Geometry.DiskPlane
public import Flows.Anosov.Geometry.DiskTangent

/-! # Regular labels for transverse line fields -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Normal
open Flows.Anosov.Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {p : M} {x : Coordinates} {η t : ℝ}
variable {u : ℝ × ℝ} {h : ℝ}
variable {L K : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}
  {f : ℝ × ℝ →L[ℝ] ℝ} {l : ℝ × ℝ → ℝ}

/-- Annihilation of a projected line.
Check the derivative on a normalized representative. -/
theorem vanishes (hL : letI := A.smooth; LineField L) (ha : Aligned A b L K p)
    (hf : f (1,field A L b p) = 0) (v : TangentSpace I₃ p) (hv : v ∈ L p) :
    f (plane A b p v) = 0 := by
  by_cases h : v = 0
  · simp [h]
  have hl := A.len_pos p h
  have hm : A.len p ((A.len p v)⁻¹ • v) = 1 := by
    rw [A.len_smul,abs_of_pos (inv_pos.mpr hl),inv_mul_cancel₀ hl.ne']
  have h₁ := (ha.2.2.1 _ ((L p).smul_mem _ hv) hm).1
  have h₂ : (plane A b p v).1 ≠ 0 := by
    intro he
    simp [map_smul,he] at h₁
    norm_num at h₁
  have h₃ : plane A b p v = (plane A b p v).1 • (1,field A L b p) := by
    rw [field_eq hL hv h,read]
    ext <;> simp [mul_div_cancel₀ _ h₂]
  rw [h₃,map_smul,hf,smul_zero]

/-- Transversality to the second line.
Use alignment and the normalization on the vertical transversal. -/
theorem transverse (hL : letI := A.smooth; LineField L) (ha : Aligned A b L K p)
    (hf : f (1,field A L b p) = 0) (hg : f (0,1) = 1)
    (w : TangentSpace I₃ p) (hw : w ∈ K p) (hn : A.len p w = 1) :
    f (plane A b p w) ≠ 0 := by
  obtain ⟨v,hv,hm⟩ := A.unit_section p hL
  obtain ⟨hx,_,hy⟩ := ha.2.2.1 _ hv hm
  have hr : |field A L b p| ≤ 1 := by
    rw [field_eq hL hv (unit_ne hm),read,abs_div]
    exact (div_le_one (by linarith : 0 < |(plane A b p v).1|)).mpr (by linarith)
  obtain ⟨hx',_,hy'⟩ := ha.2.2.2 _ hw hn
  let a := (plane A b p w).1
  let c := (plane A b p w).2
  have h₁ : plane A b p w = a • (1,field A L b p) + (c-a*field A L b p) • (0,1) := by
    ext <;> simp [a,c]
  rw [h₁,map_add,map_smul,map_smul,hf,hg,smul_zero,zero_add,smul_eq_mul,mul_one]
  apply sub_ne_zero.mpr
  intro he
  have h₂ : |c| ≤ |a| := by
    rw [he,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) hr
  change 3/4 < |c| at hx'
  change |a| < 1/4 at hy'
  linarith

/-- Label on a transverse disk.
Distinguish the projected leaves by a regular function with nonzero transverse derivative. -/
structure DiskLabel (A : Flow M) (b : Chart M)
    (L K : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)) (η : ℝ) (p : M)
    (l : ℝ × ℝ → ℝ) : Prop where
  smooth : Smooth b
  source : p ∈ b.source
  vertical : (coords b p (A.X p)).2 ≠ 0
  regular : HolderDerivative η l (b p).1
  origin : l (b p).1 = 0
  first : ∀ᶠ y in 𝓝 (b p).1, (velocity A b (y,(b p).2)).2 ≠ 0 ∧
    ∀ v ∈ L (b.symm (y,(b p).2)), fderiv ℝ l y (plane A b (b.symm (y,(b p).2)) v) = 0
  second : ∃ w ∈ K p, fderiv ℝ l (b p).1 (plane A b p w) ≠ 0

/-- Existence of an aligned label.
Restrict the regular slope field to a disk and apply the planar first integral. -/
theorem aligned_disk_label (p : M) (hL : letI := A.smooth; LineField L)
    (hK : letI := A.smooth; LineField K) (hr : RegularLine A L K η)
    (he : 0 < η) (he' : η ≤ 1) :
    ∃ b l, DiskLabel A b L K η p l ∧ ∀ᶠ q in 𝓝 p, Aligned A b L K q := by
  obtain ⟨ι,_,H,_,D,_,hD,h⟩ := hr
  obtain ⟨i,hp,hx⟩ := H.covers p
  let b := H.b i
  let r := fun y : ℝ × ℝ => (y,(b p).2)
  have hd : HolderDerivative η (value A L b) (b p) := by
    apply HolderDerivative.of_open he hD (H.openU i) hx
    exact fun y hy => ⟨(h i y hy).1.1,fun z hz _ => (h i z hz).2 y hy⟩
  have h₁ : ContDiffAt ℝ 2 r (b p).1 := contDiffAt_id.prodMk contDiffAt_const
  have h₂ : HolderDerivative η (value A L b ∘ r) (b p).1 :=
    hd.comp (f := r) (HolderDerivative.of_two he.le he' h₁) he.le
  obtain ⟨l,hl,hl',h₃,h₄⟩ := FirstIntegral.plane h₂ he he'
  have h₅ := H.aligned i _ (subset_closure hx)
  have ha : Aligned A b L K p := by
    simpa only [(H.b i).left_inv hp] using h₅.self_of_nhds
  have ha' : ∀ᶠ q in 𝓝 p, Aligned A b L K q := by
    simpa only [b,(H.b i).left_inv hp] using h₅
  refine ⟨b,l,⟨H.smooth i,hp,ha.2.1,hl,hl',?_,?_⟩,ha'⟩
  · have hc := (b.symm.continuousAt (b.map_source hp)).comp (f := r) h₁.continuousAt
    filter_upwards [hc.eventually h₅,h₃] with y hy hl
    exact ⟨hy.2.1,vanishes hL hy hl⟩
  obtain ⟨w,hw,hn⟩ := A.unit_section p hK
  have hf : fderiv ℝ l (b p).1 (1,field A L b (b.symm (b p))) = 0 := h₃.self_of_nhds
  rw [b.left_inv hp] at hf
  exact ⟨w,hw,transverse hL ha hf h₄ w hw hn⟩

/-- Existence of a disk label.
Keep the derivative properties of the aligned label. -/
theorem disk_label (p : M) (hL : letI := A.smooth; LineField L)
    (hK : letI := A.smooth; LineField K) (hr : RegularLine A L K η)
    (he : 0 < η) (he' : η ≤ 1) :
    ∃ b l, DiskLabel A b L K η p l := by
  obtain ⟨b,l,hl,_⟩ := aligned_disk_label p hL hK hr he he'
  exact ⟨b,l,hl⟩

end Flows.Anosov.Flow.Normal

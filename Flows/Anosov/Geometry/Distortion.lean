module

public import Flows.Anosov.Geometry.ActionRegular

/-! # Comparison of chart norms with the Riemannian length -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Normal
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {b d : Chart M} {y v : Coordinates} {S : Set Coordinates} {C : ℝ}

/-- Length of a coordinate vector.
Apply the inverse chart differential and measure its Riemannian length. -/
def length (A : Flow M) (b : Chart M) (y v : Coordinates) : ℝ :=
  A.len (b.symm y) (mfderiv Iᶜ I₃ b.symm y v)

/-- Right inverse differential.
Differentiate the local identity on the target. -/
theorem Smooth.right (hb : Smooth b) (hy : y ∈ b.target) (v : Coordinates) :
    coords b (b.symm y) (mfderiv Iᶜ I₃ b.symm y v) = v := by
  have h₁ := (hb.2.contMDiffAt (b.open_target.mem_nhds hy)).mdifferentiableAt (by decide)
  have h₂ := (hb.1.contMDiffAt (b.open_source.mem_nhds (b.map_target hy))).mdifferentiableAt
    (by decide)
  refine (mfderiv_comp_apply y h₂ h₁ v).symm.trans ?_
  have he : b ∘ b.symm =ᶠ[𝓝 y] id :=
    eventuallyEq_of_mem (b.open_target.mem_nhds hy) (fun _ hx => b.right_inv hx)
  rw [he.mfderiv_eq,mfderiv_id]
  rfl

/-- Positive length on the unit sphere.
The inverse differential has trivial kernel. -/
theorem Smooth.length_pos (A : Flow M) (hb : Smooth b) (hy : y ∈ b.target) (hv : ‖v‖ = 1) :
    0 < length A b y v := by
  apply A.len_pos
  intro h
  have he := hb.right hy v
  rw [h,map_zero] at he
  change (0 : Coordinates) = v at he
  simp [← he] at hv

/-- Continuity of length.
Vary the base point and vector in the tangent map of the inverse chart. -/
theorem Smooth.length_continuous (A : Flow M) (hb : Smooth b) (hy : y ∈ b.target) :
    ContinuousAt (fun z : Coordinates × Coordinates => length A b z.1 z.2) (y,v) := by
  let := A.smooth
  apply A.len_continuous
  let V := fun z : Coordinates × Coordinates => (⟨z.1,z.2⟩ : TangentBundle Iᶜ Coordinates)
  have h : Continuous V := (tangentBundleModelSpaceHomeomorph Iᶜ).symm.continuous
  have h₁ : ContMDiffAt (Iᶜ).tangent (I₃).tangent 2
      (tangentMap Iᶜ I₃ b.symm) (V (y,v)) :=
    (hb.2.contMDiffAt (b.open_target.mem_nhds hy)).contMDiffAt_tangentMap (by decide)
  exact h₁.continuousAt.comp (f := V) h.continuousAt

/-- Comparison of the two norms.
Use one constant in both inequalities throughout the coordinate set. -/
def Comparison (A : Flow M) (b : Chart M) (S : Set Coordinates) (C : ℝ) : Prop :=
  ∀ y ∈ S, ∀ v, length A b y v ≤ C * ‖v‖ ∧ ‖v‖ ≤ C * length A b y v

/-- Uniform comparison on a compact set.
Bound the length and its reciprocal on the product with the unit sphere. -/
theorem Smooth.comparison (A : Flow M) (hb : Smooth b) (hS : IsCompact S)
    (hs : S ⊆ b.target) : ∃ C : ℝ, 1 ≤ C ∧ Comparison A b S C := by
  let K := S ×ˢ Metric.sphere (0 : Coordinates) 1
  let f := fun z : Coordinates × Coordinates => length A b z.1 z.2
  have hk : IsCompact K := hS.prod (isCompact_sphere _ _)
  have hc : ContinuousOn f K := fun z hz =>
    (hb.length_continuous A (hs hz.1)).continuousWithinAt
  have hp : ∀ z ∈ K, 0 < f z := fun z hz =>
    hb.length_pos A (hs hz.1) (by simpa using hz.2)
  obtain ⟨c,hc'⟩ := hk.bddAbove_image hc
  obtain ⟨d,hd'⟩ := hk.bddAbove_image (hc.inv₀ fun z hz => (hp z hz).ne')
  let C := max 1 (max c d)
  have h (y) (hy : y ∈ S) (v : Coordinates) (hv : ‖v‖ = 1) :
      length A b y v ≤ C ∧ 1 ≤ C * length A b y v := by
    have hz : (y,v) ∈ K := ⟨hy,by simpa using hv⟩
    refine ⟨(hc' (mem_image_of_mem f hz)).trans
      ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
    apply (div_le_iff₀ (hp _ hz)).mp
    rw [one_div]
    exact (hd' (mem_image_of_mem _ hz)).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,le_max_left _ _,fun y hy v => ?_⟩
  by_cases hv : v = 0
  · let := A.metric
    rw [hv,length]
    erw [map_zero]
    simp [len]
  have hn := norm_pos_iff.mpr hv
  obtain ⟨h₁,h₂⟩ := h y hy (‖v‖⁻¹ • v) (norm_smul_inv_norm hv)
  have he : length A b y (‖v‖⁻¹ • v) = length A b y v / ‖v‖ := by
    unfold length
    erw [map_smul,A.len_smul,abs_of_pos (inv_pos.mpr hn),div_eq_inv_mul]
  rw [he] at h₁ h₂
  rw [← mul_div_assoc] at h₂
  exact ⟨(div_le_iff₀ hn).mp h₁, by simpa using (le_div_iff₀ hn).mp h₂⟩

end Flows.Anosov.Flow.Normal

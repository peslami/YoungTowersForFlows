module

public import Flows.Anosov.Geometry.HeightsAdapted

/-! # Projected endpoints of strong sides -/

@[expose] public section
open Manifold Bundle Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}
    {p q : M} {u v : ℝ × ℝ} {L : ∀ z : M, Submodule ℝ (TangentSpace I₃ z)}

/-- Projected endpoints.
Evaluate the projected segment at its two endpoints. -/
theorem StrongSide.ends (h : StrongSide b L p q u v) : (b p).1 = u ∧ (b q).1 = v := by
  obtain ⟨γ,rfl,rfl,_,hs,_⟩ := h
  exact ⟨by simpa using (hs 0 (left_mem_Icc.mpr zero_le_one)).2,
    by simpa using (hs 1 (right_mem_Icc.mpr zero_le_one)).2⟩

/-- Projected tangent vector.
Differentiate the projected segment at an interior parameter. -/
theorem StrongSide.vector (h : StrongSide b L p q u v) (hb : A.Adapted b) :
    ∃ z ∈ b.source, ∃ w ∈ L z, (mfderiv I₃ Iᶜ b z w).1 = v-u := by
  obtain ⟨γ,_,_,hc,hs,ht⟩ := h
  let t : ℝ := 1/2
  have h₁ : t ∈ Ioo (0:ℝ) 1 := by norm_num [t]
  have h₂ := Icc_mem_nhds h₁.1 h₁.2
  have hz := (hs t (Ioo_subset_Icc_self h₁)).1
  refine ⟨γ t,hz,_,ht t h₁,?_⟩
  have hd := (hc.contMDiffAt h₂).mdifferentiableAt one_ne_zero
  have hm := mfderiv_comp_apply t (hb.forward hz) hd 1
  rw [mfderiv_eq_fderiv] at hm
  have hf := (mdifferentiableAt_iff_differentiableAt.mp ((hb.forward hz).comp t hd)).hasFDerivAt
  have he : (fun s => (b (γ s)).1) =ᶠ[𝓝 t] side u v :=
    eventuallyEq_of_mem h₂ fun a ha => (hs a ha).2
  have hh := hf.fst.hasDerivAt
  rw [← hm]
  exact hh.unique ((side_deriv u v t).congr_of_eventuallyEq he)

/-- Stable side.
Its tangent direction has zero first component. -/
theorem StrongSide.first (h : StrongSide b A.stable p q u v)
    (hb : A.Adapted b) : v.1 = u.1 := by
  obtain ⟨z,hz,w,hw,he⟩ := h.vector hb
  rw [← sub_eq_zero,← Prod.fst_sub,← he]
  exact (hb.2.2.2.2 z hz).1 w hw

/-- Unstable side.
Its tangent direction has zero second component. -/
theorem StrongSide.second (h : StrongSide b A.unstable p q u v)
    (hb : A.Adapted b) : v.2 = u.2 := by
  obtain ⟨z,hz,w,hw,he⟩ := h.vector hb
  rw [← sub_eq_zero,← Prod.snd_sub,← he]
  exact (hb.2.2.2.2 z hz).2 w hw

end Flows.Anosov.Flow

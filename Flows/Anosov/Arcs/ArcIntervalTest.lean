module

public import Flows.Anosov.Arcs.ArcEndpointMass

/-! # Uniform estimates before normalization -/

@[expose] public section
open Flows.Framework
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Arcs
variable {a b δ η H : ℝ} {D I : Set ℝ} {ν : Measure ℝ}
variable {c t A B G : ℝ}

/-- The cutoff width decreases at half the rate in
the weighted estimate. The resulting rate depends only on
that rate and the exponent in the mass estimate. -/
theorem balance (hc : 0 < c) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G) (η : ℝ) :
    let δ := Real.exp (-(c/2)*t)
    (B * δ^η + B * δ^η) * (2*G) + A * Real.exp (-c*t) * (1+δ⁻¹) * G ≤
      (4*B+2*A) * Real.exp (-min (c/2*η) (c/2)*t) * G := by
  intro δ
  let E := Real.exp (-min (c/2*η) (c/2)*t)
  have h₁ : δ^η ≤ E := by
    unfold δ E
    rw [← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right (min_le_left (c/2*η) (c/2)) ht]
  have h₂ : Real.exp (-c*t) * (1+δ⁻¹) ≤ 2*E := by
    unfold δ E
    rw [mul_add,mul_one,← Real.exp_neg,← Real.exp_add,two_mul]
    have h := mul_le_mul_of_nonneg_right (min_le_right (c/2*η) (c/2)) ht
    apply add_le_add <;> apply Real.exp_le_exp.mpr <;> linarith [mul_nonneg hc.le ht]
  rw [mul_assoc A]
  calc
    _ ≤ (B*E+B*E)*(2*G) + A*(2*E)*G := by gcongr
    _ = _ := by unfold E; ring

/-- The constant in the unnormalized estimate is
uniform even when the support interval is narrower than the cutoff. -/
theorem interval_test [IsFiniteMeasure ν] (hi : IsCompact I)
    (ho : OrdConnected D) (hs : D ⊆ I) (hd : (interior D).Nonempty)
    (hc : 0 < c) (ht : 0 ≤ t) (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hsmall : ∀ a b δ : ℝ, a < b → Icc a b ⊆ I → b-a ≤ δ →
      ν.real (Icc a b) ≤ B * δ ^ η)
    {f : ℝ → ℝ} (hf : Integrable f ν) (hb : ∀ x, |f x| ≤ 2*G)
    (h : ∀ w : ℝ → ℝ, Function.support w ⊆ D → ∀ F, HolderControl w 1 F →
      |∫ x, w x*f x ∂ν| ≤ A * Real.exp (-c*t) * F * G) :
    |∫ x in D, f x ∂ν| ≤ (4*B+2*A) * Real.exp (-min (c/2*η) (c/2)*t) * G := by
  obtain ⟨a,b,hab,hl,hu,hi'⟩ := endpoints hi ho hs hd
  let δ := Real.exp (-(c/2)*t)
  have hδ : 0 < δ := Real.exp_pos _
  have hleft := hsmall a (min b (a+δ)) δ (lt_min hab (by linarith))
    ((Icc_subset_Icc le_rfl (min_le_left _ _)).trans hi') (by linarith [min_le_right b (a+δ)])
  have hright := hsmall (max a (b-δ)) b δ (max_lt hab (by linarith))
    ((Icc_subset_Icc (le_max_left _ _) le_rfl).trans hi') (by linarith [le_max_right a (b-δ)])
  obtain ⟨hs',_,hw⟩ := taper_bounds hδ a b
  have he := (taper_error hδ ho hl hu hf hb).trans
    (mul_le_mul_of_nonneg_right (add_le_add hleft hright) (by positivity))
  have hh := h _ (hs'.trans hl) _ hw
  have H := (abs_add_le _ _).trans (add_le_add he hh)
  rw [sub_add_cancel] at H
  exact H.trans (balance hc ht hA hB hG η)

end Flows.Anosov.Arcs

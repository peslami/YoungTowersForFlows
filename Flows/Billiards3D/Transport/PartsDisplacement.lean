import Flows.Billiards3D.Transport.PartsTangent

/-! # Tangential displacement in a chart on a wave front -/

open Billiard3D MeasureTheory Set
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Chart
open Angular

variable {u : E2} {C A E c : ℝ}

/-- A linear field applied to a vector with controlled derivative. -/
theorem apply_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : E2 → E3 →L[ℝ] V} {Z : E2 → E3}
    (hc : 0 < c) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hr : DifferentiableAt ℝ R u) (hr₁ : ‖R u‖ ≤ C) (hr₂ : ‖fderiv ℝ R u‖ ≤ C/c)
    (hz : DifferentiableAt ℝ Z u) (hz₁ : ‖Z u‖ ≤ E) (hz₂ : ‖fderiv ℝ Z u‖ ≤ E/c) :
    let Y := fun x => R x (Z x)
    DifferentiableAt ℝ Y u ∧ ‖Y u‖ ≤ 2*C*E ∧ ‖fderiv ℝ Y u‖ ≤ 2*C*E/c := by
  refine ⟨hr.clm_apply hz,((R u).le_opNorm _).trans ?_,?_⟩
  · exact (mul_le_mul hr₁ hz₁ (norm_nonneg _) hC).trans (by nlinarith)
  · rw [(hr.hasFDerivAt.clm_apply hz.hasFDerivAt).fderiv]
    apply (norm_add_le _ _).trans
    have hb : ‖(fderiv ℝ R u).flip (Z u)‖ ≤ ‖fderiv ℝ R u‖*‖Z u‖ := by
      simpa using (fderiv ℝ R u).flip.le_opNorm (Z u)
    exact (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hr₁ hz₂ (norm_nonneg _) hC))
      (hb.trans (mul_le_mul hr₂ hz₁ (norm_nonneg _) (div_nonneg hC hc.le)))).trans
      (le_of_eq (by ring))

/-- Tangential variation, with the inverse cosine at this impact. -/
theorem tangent_bound {R : E2 → E3 →L[ℝ] E2} {b : E2 → End3} {Z : E2 → E3}
    (hc : c ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hr : DifferentiableAt ℝ R u) (hr₁ : ‖R u‖ ≤ C) (hr₂ : ‖fderiv ℝ R u‖ ≤ C/c)
    (hb : DifferentiableAt ℝ b u) (hb₁ : ‖b u‖ ≤ A) (hb₂ : ‖fderiv ℝ b u‖ ≤ A/c)
    (hz : DifferentiableAt ℝ Z u) (hz₁ : ‖Z u‖ ≤ E) (hz₂ : ‖fderiv ℝ Z u‖ ≤ E) :
    let Y := fun x => R x (b x (Z x))
    DifferentiableAt ℝ Y u ∧ ‖Y u‖ ≤ 2*C*(2*A*E) ∧ ‖fderiv ℝ Y u‖ ≤ 2*C*(2*A*E)/c := by
  obtain ⟨hd,h₁,h₂⟩ := apply_bound hc.1 hA hE hb hb₁ hb₂ hz hz₁
    (hz₂.trans (le_div_self hE hc.1 hc.2))
  exact apply_bound hc.1 hC (by positivity) hr hr₁ hr₂ hd h₁ h₂

end Flows.Billiards3D.Front.Rotation.Chart

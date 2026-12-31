import Flows.Billiards3D.Transport.StartVariationBound
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Integration of a locally Lipschitz flux derivative -/

open Billiard3D MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {f : E2 → ℝ}

/-- An integrable bound for all short translations. -/
theorem translation_bound (hf : LocallyLipschitz f) (hc : HasCompactSupport f) :
    ∃ b : E2 → ℝ, Integrable b ∧ ∀ u, ∀ x ∈ ball (0:E2) 1,
      ‖f (u+x)-f u‖ ≤ b u*‖x‖ := by
  obtain ⟨r,hr⟩ := hc.isBounded.subset_closedBall (0:E2)
  obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:E2) (r+2)) hf.locallyLipschitzOn
  refine ⟨(closedBall (0:E2) (r+1)).indicator (fun _ => (C:ℝ)),
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne),?_⟩
  intro u x hx
  rw [mem_ball,dist_zero_right] at hx
  by_cases hu : u ∈ closedBall (0:E2) (r+1)
  · rw [indicator_of_mem hu]
    rw [mem_closedBall,dist_zero_right] at hu
    have he : u+x ∈ closedBall (0:E2) (r+2) := by
      rw [mem_closedBall,dist_zero_right]
      linarith [norm_add_le u x]
    have h := hC.dist_le_mul _ he u (by rw [mem_closedBall,dist_zero_right]; linarith)
    simpa only [dist_eq_norm,add_sub_cancel_left] using h
  · rw [indicator_of_notMem hu,zero_mul]
    rw [mem_closedBall,dist_zero_right] at hu
    have hz : u+x ∉ tsupport f := by
      intro h
      have he := hr h
      rw [mem_closedBall,dist_zero_right] at he
      have H := norm_sub_le (u+x) x
      rw [add_sub_cancel_right] at H
      linarith
    have hy : u ∉ tsupport f := by
      intro h
      have he := hr h
      rw [mem_closedBall,dist_zero_right] at he
      linarith
    rw [image_eq_zero_of_notMem_tsupport hz,image_eq_zero_of_notMem_tsupport hy,sub_zero,norm_zero]

/-- Translation invariance kills the integrated derivative. -/
theorem integral_gradient (hf : LocallyLipschitz f) (hc : HasCompactSupport f)
    (hd : ∀ᵐ x, DifferentiableAt ℝ f x) :
    Integrable (fderiv ℝ f) ∧ ∫ u, fderiv ℝ f u = 0 := by
  obtain ⟨b,hb,h⟩ := translation_bound hf hc
  have hm : Measurable (fderiv ℝ f) := by fun_prop
  have hi : Integrable (fun u => f (u+0)) := by
    simpa using hf.continuous.integrable_of_hasCompactSupport hc
  have H := hasFDerivAt_integral_of_dominated_loc_of_lip' (𝕜 := ℝ)
    (F := fun x u => f (u+x)) (ball_mem_nhds (0:E2) zero_lt_one)
    (fun x _ => (hf.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    hi hm.aestronglyMeasurable (ae_of_all _ (fun u x hx => by simpa using h u x hx)) hb (by
      filter_upwards [hd] with u hu
      have ha := (hasFDerivAt_id (𝕜 := ℝ) (0:E2)).const_add u
      have he := (show DifferentiableAt ℝ f (u+0) by simpa using hu).hasFDerivAt.comp (0:E2) ha
      simp at he
      exact he)
  refine ⟨H.1,?_⟩
  have hD := H.2
  simp_rw [integral_add_right_eq_self f] at hD
  exact hD.unique (hasFDerivAt_const _ _)

end Flows.Billiards3D.Front.Rotation

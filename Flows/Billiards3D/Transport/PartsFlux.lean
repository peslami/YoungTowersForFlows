import Flows.Billiards3D.Transport.PartsTranslation

/-! # Compactly supported Lipschitz fluxes and local tests -/

open Billiard3D MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {f : E2 → ℝ}


variable {φ : E2 → ℝ}

/-- One exceptional set for all directions. -/
theorem compact_ae (hf : LocallyLipschitz f) (hc : HasCompactSupport f) :
    ∀ᵐ x, DifferentiableAt ℝ f x := by
  obtain ⟨r,hr⟩ := hc.isBounded.subset_closedBall (0:E2)
  obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:E2) (r+1)) hf.locallyLipschitzOn
  filter_upwards [hC.ae_differentiableWithinAt_of_mem (μ := volume)] with x hx
  by_cases h : x ∈ tsupport f
  · have he : x ∈ ball (0:E2) (r+1) := closedBall_subset_ball (lt_add_one r) (hr h)
    exact (hx (ball_subset_closedBall he)).differentiableAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds he) ball_subset_closedBall)
  exact (HasFDerivAt.of_notMem_tsupport ℝ h).differentiableAt

/-- The flux times a test is locally Lipschitz. -/
theorem flux_lip (hf : LocallyLipschitz f) (hp : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 φ x) :
    LocallyLipschitz (f * φ) := by
  intro x
  by_cases h : x ∈ tsupport f
  · obtain ⟨A,S,hS,hf'⟩ := hf x
    obtain ⟨B,U,hU,hg'⟩ := (hp x h).exists_lipschitzOnWith
    let p : E2 → ℝ × ℝ := fun u => (f u,φ u)
    have h₁ : ContinuousAt p x := hf.continuous.continuousAt.prodMk_nhds (hp x h).continuousAt
    have h₂ : ContDiff ℝ 1 (fun y : ℝ × ℝ => y.1*y.2) := by fun_prop
    obtain ⟨M,V,hV,hm⟩ := h₂.locallyLipschitz (p x)
    refine ⟨M * (max A B),(S ∩ U) ∩ p ⁻¹' V,inter_mem (inter_mem hS hU) (h₁ hV),?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    refine (hm.dist_le_mul (p y) hy.2 (p z) hz.2).trans ?_
    rw [NNReal.coe_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Prod.dist_eq]
    exact max_le ((hf'.dist_le_mul _ hy.1.1 _ hz.1.1).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left A B) dist_nonneg))
      ((hg'.dist_le_mul _ hy.1.2 _ hz.1.2).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right A B) dist_nonneg))
  · refine ⟨0,{y | f y = 0},notMem_tsupport_iff_eventuallyEq.mp h,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    simp [show f y = 0 from hy,show f z = 0 from hz]

end Flows.Billiards3D.Front.Rotation

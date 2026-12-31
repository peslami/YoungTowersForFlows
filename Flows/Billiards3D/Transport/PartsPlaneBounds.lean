import Flows.Billiards3D.Transport.PartsField

/-! # Size and variation of transverse curvature -/

open Billiard3D Set Metric
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transverse

/-- Uniform transverse curvature bounds on a tilted disk. -/
theorem plane_bounds (U L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Plane) {D : Set E2} {τ : E2 → ℝ} {g : E2 → E2} {z a : E2},
      Regular D τ g L → ‖a‖ ≤ 1/4 → (∀ u ∈ D, |time τ z a u| ≤ U) →
      ∀ u ∈ D, ‖curvature F g a u‖ ≤ C ∧ ∀ v ∈ D,
        ‖curvature F g a u - curvature F g a v‖ ≤ C*‖u-v‖ := by
  obtain ⟨A,hA,h⟩ := operator_bounds U L
  refine ⟨max A (A*(1+3*L)),hA.trans (le_max_left _ _),?_⟩
  intro F D τ g z a hr ha ht u hu
  let X : E2 → FieldData := fun v => (data F τ g z a v,dir F)
  have hx (v) (hv : v ∈ D) : X v ∈ box U L ×ˢ closedBall (0:E3 →L[ℝ] E2) 1 := by
    refine ⟨data_mem F (inside (hr.small v hv) ha) (ht v hv) (hr.bound v hv),?_⟩
    change dir F ∈ closedBall _ _
    rw [mem_closedBall,dist_zero_right,dir,ContinuousLinearMap.adjoint.norm_map]
    exact F.E.norm_toContinuousLinearMap_le
  have eq (v) (hv : v ∈ D) : curvature F g a v = operator (X v) := by
    rw [curvature,← (data_eq F (inside (hr.small v hv) ha) (hr.grad v hv)
      ((hr.smooth v hv).1.differentiableAt one_ne_zero) z).2]
    rfl
  rw [eq u hu]
  obtain ⟨hm,hl⟩ := h _ (hx u hu)
  refine ⟨hm.trans (le_max_left _ _),fun v hv => ?_⟩
  rw [eq v hv]
  apply (hl _ (hx v hv)).trans
  have he : ‖X u-X v‖ = ‖data F τ g z a u-data F τ g z a v‖ := by
    simp [X,Prod.norm_def]
  rw [he]
  exact (mul_le_mul_of_nonneg_left (hr.data_gap hu hv ha F z) hA).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Flows.Billiards3D.Front.Rotation.Transverse

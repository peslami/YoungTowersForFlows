import Flows.Billiards3D.Transport.GuardDiscard
import Flows.Billiards3D.Transport.StartVariationBound
import Flows.Billiards3D.Transport.TransportSum

/-! # The initial signed density on disk labels -/

open Billiard3D MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
variable {C δ e : ℝ} {z a : E2} {m ψ : E2 → ℝ} {κ : ℝ → ℝ}

/-- Signed endpoints and the opposite clock correction.
The plane label measure already contains the inverse squared radius. -/
def seed (δ : ℝ) (z a : E2) (m : E2 → ℝ) (κ : ℝ → ℝ) (p : E2 × ℝ) (s : ℝ) :=
  δ^2 * m p.1 * (if p.2 = 1 then κ s else if p.2 = 0 then -κ s
    else ⟪a,p.1-z⟫ * deriv κ s)

/-- The kernel bound at the scale of the plane area. -/
theorem scaled_kernel (h : Kernels z δ e C m ψ κ) (hd : 0 < δ) (hc : 0 ≤ C) (u : E2) :
    |δ^2*m u| ≤ 2*C := by
  by_cases h₀ : m u = 0
  · simp [h₀,hc]
  let v : E2 := EuclideanSpace.single 0 1
  let y := z+δ • v
  have hv : ‖y-z‖ = δ := by
    simp [y,v,norm_smul,abs_of_pos hd]
  have hy : m y = 0 := by
    by_contra hn
    have h₁ := h.disk y hn
    rw [mem_ball,dist_eq_norm,hv] at h₁
    exact lt_irrefl _ h₁
  have h₂ : ‖u-z‖ < δ := by simpa only [mem_ball,dist_eq_norm] using h.disk _ h₀
  have h₃ : dist u y ≤ 2*δ := by
    rw [dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (by rw [norm_sub_rev z y,hv]; linarith)
  have h₄ := h.plane_bound.variation u y
  rw [hy,sub_zero,Real.norm_eq_abs,Real.rpow_one] at h₄
  rw [abs_mul,abs_of_pos (sq_pos_of_pos hd)]
  apply (mul_le_mul_of_nonneg_left (h₄.trans
    (mul_le_mul_of_nonneg_left h₃ h.plane_bound.nonneg)) (sq_nonneg δ)).trans_eq
  field_simp

/-- Measurable initial density. -/
theorem seed_meas (h : Kernels z δ e C m ψ κ) (hk : ContDiff ℝ 1 κ) :
    Measurable (Function.uncurry (seed δ z a m κ)) := by
  have hm := h.plane.meas
  have hκ := h.clock.meas
  have hd := (hk.continuous_deriv le_rfl).measurable
  unfold Function.uncurry seed
  apply Measurable.mul
  · exact measurable_const.mul (hm.comp measurable_fst.fst)
  exact Measurable.ite (measurableSet_eq_fun measurable_fst.snd measurable_const)
    (hκ.comp measurable_snd) (Measurable.ite
      (measurableSet_eq_fun measurable_fst.snd measurable_const)
      (hκ.comp measurable_snd).neg (by fun_prop))

end Flows.Billiards3D.Front.Rotation.Transport

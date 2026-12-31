import Flows.Billiards3D.Transport.WeakArea
import Flows.Billiards3D.Transport.TransportSeed

/-! # The plane density in the coordinates of a collision chart -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard
variable {D : Disk} {U : Bounds} {l : ℝ} {k : ℕ} {ψ : E2 → E2} {x : E2}

/-- Common local contraction bound including depth zero. -/
theorem At.lip (h : D.At U l k ψ x) :
    DifferentiableAt ℝ ψ x ∧ ∃ s ∈ 𝓝 x, ∀ u ∈ s, ∀ v ∈ s,
      dist (ψ u) (ψ v) ≤ (1+U.M)*dist u v := by
  have hn := U.nonneg.2.1
  rcases h with ⟨_,rfl⟩|⟨m,hm,hx⟩
  · exact ⟨differentiableAt_id,univ,univ_mem,fun u _ v _ =>
      le_mul_of_one_le_left dist_nonneg (by linarith)⟩
  refine ⟨(hm.change.smooth _ hx).differentiableAt one_ne_zero,m.D,
    hm.change.domain.mem_nhds hx,?_⟩
  intro u hu v hv
  rw [dist_eq_norm,dist_eq_norm]
  have hb := mul_le_of_le_one_right hn
    (pow_le_one₀ (D.P.νs_pos D.P.a_pos).le (D.P.νs_lt_one D.P.a_pos).le (n := k))
  exact (hm.contraction u hu v hv).trans (mul_le_mul_of_nonneg_right
    (hb.trans (by linarith)) (norm_nonneg _))

/-- Uniform normalized density and gradient. -/
theorem kernel_bound (U : Bounds) {C : ℝ} (hc : 0 ≤ C) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ {D : Disk} {φ : E2 → ℝ} {κ : ℝ → ℝ},
      D.Ready U → Kernels D.z D.δ D.e C D.m φ κ → ContDiff ℝ 1 D.m →
      ∀ {l : ℝ} {k : ℕ} {ψ : E2 → E2} {x : E2}, D.At U l k ψ x →
      let j := fun u => D.δ^2*D.m (ψ u)
      DifferentiableAt ℝ j x ∧ |j x| ≤ J ∧
        ‖fderiv ℝ j x‖ ≤ J*(width D.δ D.e D.θ k)⁻¹ := by
  have hn := U.nonneg.2.1
  refine ⟨2*C+C*(1+U.M),by positivity,?_⟩
  intro D φ κ r h hm l k ψ x ha j
  obtain ⟨hd,s,hs,hl⟩ := ha.lip
  have hδ := r.radius.1
  refine ⟨((hm.differentiable one_ne_zero _).comp x hd).const_mul _,
    (scaled_kernel h hδ hc _).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  have hw : width D.δ D.e D.θ k ≤ D.δ := by
    refine (width_le hδ r.aperture.1 r.decay k).1.trans ?_
    rw [width,pow_zero,mul_one]
    exact Real.sqrt_le_iff.mpr ⟨hδ.le,by rw [sq]; exact mul_le_mul_of_nonneg_left r.aperture.2 hδ.le⟩
  have hp := width_pos hδ r.aperture.1 r.decay.1 k
  have hj : LipschitzOnWith ⟨C*(1+U.M)/D.δ,by positivity⟩ j s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hb := h.plane_bound.variation (ψ u) (ψ v)
    rw [Real.rpow_one] at hb
    rw [dist_eq_norm,show j u - j v = D.δ^2*(D.m (ψ u)-D.m (ψ v)) by unfold j; ring,
      norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hb.trans
      (mul_le_mul_of_nonneg_left (hl u hu v hv) h.plane_bound.nonneg)) (sq_nonneg _)).trans_eq ?_
    change _ = C*(1+U.M)/D.δ * _
    field_simp
  refine (norm_fderiv_le_of_lipschitzOn ℝ hs hj).trans ?_
  change C*(1+U.M)/D.δ ≤ _
  rw [← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ C*(1+U.M)) hp hw).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hp.le)

end Flows.Billiards3D.Front.Rotation.Transport.Disk

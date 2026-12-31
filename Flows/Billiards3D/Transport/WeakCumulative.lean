import Flows.Billiards3D.Transport.WeakSum
import Flows.Billiards3D.Transport.WeakPosition

/-! # Derivative of the cumulative cutoff in final coordinates -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard

/-- Uniform estimate along retained rays.
The constant is chosen before the disk, tilt and collision depth. -/
theorem cumulative (U : Bounds) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {D : Disk}, D.Ready U → ∀ {l : ℝ}, l ∈ Ioo (0:ℝ) 1 →
      ∀ {k : ℕ} {ψ : E2 → E2} {x : E2}, D.At U l k ψ x → (ψ x,l) ∈ D.live (k+1) →
      let g := fun u => ∏ i ∈ Finset.range (k+1), D.cut i (ψ u,l)
      DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ B*(width D.δ D.e D.θ k)⁻¹ := by
  obtain ⟨C,hc,h⟩ := cut_derivative U.adm
  obtain ⟨M,hm,hp⟩ := position_bound U
  have hr := U.P.νs_lt_one U.P.a_pos
  have hn := sub_pos.mpr hr
  refine ⟨C*M*(1-U.P.νs U.P.a)⁻¹,by positivity,?_⟩
  intro D r l hl k ψ x hψ hx
  have hd := hp r hl hψ hx
  have hu : ContinuousAt ψ x := by
    rcases hψ with ⟨_,rfl⟩|⟨m,hm',hx'⟩
    · exact continuousAt_id
    exact (hm'.change.smooth x hx').continuousAt
  have hw := width_pos r.radius.1 r.aperture.1 r.decay.1
  have hs := width_le r.radius.1 r.aperture.1 r.decay
  refine past_bound (f := fun i u => D.cut i (ψ u,l))
    ⟨(U.P.νs_pos U.P.a_pos).le,hr⟩ (mul_nonneg hc hm)
    (antitone_nat_of_succ_le fun i => (hs i).2) (hw k) ?_
  intro i hi
  have ht : width D.δ D.e D.θ i ∈ Ioc (0:ℝ) (1/2) :=
    ⟨hw i,(hs i).1.trans (le_min_iff.mp r.small).1⟩
  have he : ∀ᶠ u in 𝓝 x, ‖(D.pos i (ψ u,l)).2‖ = 1 := by
    filter_upwards [hu.eventually (isOpen_ball.mem_nhds hx.1)] with u hmem
    exact (r.omega (p := (ψ u,l)) hmem hl i).1.2.1
  rw [← r.table,← r.params] at h
  obtain ⟨hf,hb⟩ := h ht (hd i hi).1 he
  have hg := globalCut_range D.T D.P (width D.δ D.e D.θ i) (D.pos i (ψ x,l))
  refine ⟨hf,by rw [cut,Real.norm_eq_abs,abs_of_nonneg hg.1]; exact hg.2,hb.trans ?_⟩
  rw [mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hd i hi).2 hc) ht.1.le

end Flows.Billiards3D.Front.Rotation.Transport.Disk

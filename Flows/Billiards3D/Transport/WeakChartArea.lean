import Flows.Billiards3D.Transport.WeakPoint

/-! # Common coordinate estimates on initial and descendant planes -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard History
variable {D : Disk} {U : Bounds} {l : ℝ} {k : ℕ} {ψ : E2 → E2} {S : Set E2}

/-- Common area estimates including the initial plane. -/
theorem Ready.chart_area (r : D.Ready U) (hl : l ∈ Ioo (0:ℝ) 1)
    (h : (k = 0 ∧ ψ = id ∧ S = ball D.z D.δ) ∨
      ∃ m, D.Leaf l k U.K U.M U.C m ψ ∧ S = m.D) :
    Change S ψ ∧ (∀ x ∈ S, LocalLip (jac ψ) x) ∧ (∀ x ∈ S, D.At U l k ψ x) ∧
    ∀ᵐ x ∂volume, x ∈ S → (ψ x,l) ∈ D.live (k+1) →
      DifferentiableAt ℝ (jac ψ) x ∧
      ∀ v, |fderiv ℝ (jac ψ) x v / jac ψ x| ≤ U.C*(width D.δ D.e D.θ k)⁻¹*‖v‖ := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨m,h,rfl⟩
  · have hdet : (ContinuousLinearMap.id ℝ E2).det = 1 := LinearMap.det_id
    have he : jac (id : E2 → E2) = fun _ => 1 := by ext; simp [jac,hdet]
    refine ⟨⟨isOpen_ball,fun _ _ => contDiffAt_id,injOn_id _,fun _ _ => by simp [hdet]⟩,
      fun _ _ => by rw [he]; exact of_c1 contDiffAt_const,
      fun _ _ => Or.inl ⟨rfl,rfl⟩,?_⟩
    rw [he]
    have hc := U.nonneg.2.2.1
    have hw := (r.width_range 0).1
    exact .of_forall fun x _ _ => ⟨differentiableAt_const _,fun v => by
      simp
      positivity⟩
  exact ⟨h.change,h.area,fun _ hx => Or.inr ⟨m,h,hx⟩,r.area hl h⟩

end Flows.Billiards3D.Front.Rotation.Transport.Disk

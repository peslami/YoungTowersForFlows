import Flows.Billiards3D.Transport.WeakFlux
import Flows.Billiards3D.Transport.WeakCorrection
import Flows.Billiards3D.Transport.TransportJetBound

/-! # The signed correction in a plane chart -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard
variable {D : Disk} {U : Bounds} {l : ℝ} {k : ℕ} {ψ W : E2 → E2} {x : E2}

/-- Contraction of the product of cutoffs. -/
theorem prefix_le (D : Disk) (p : E2 × ℝ) (k : ℕ) :
    |∏ i ∈ Finset.range k, D.cut i p| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
  intro i _
  have h := globalCut_range D.T D.P (width D.δ D.e D.θ i) (D.pos i p)
  rw [cut,abs_of_nonneg h.1]
  exact h.2

/-- Correction at a point of differentiability.
The density includes the squared disk radius. The final Jacobian
cancels against the Jacobian of the original area measure. -/
theorem correction_point {C J E R : ℝ} (hl : l ∈ Ioo (0:ℝ) 1)
    (hf : divergence (fun u => D.Y k (u,l)) (ψ x) * jac ψ x =
      divergence (fun u => jac ψ u • (D.weight (k+1) (ψ u,l) • W u)) x)
    (hr : DifferentiableAt ℝ (jac ψ) x) (hn : jac ψ x ≠ 0)
    (hd : ∀ v, |fderiv ℝ (jac ψ) x v / jac ψ x| ≤ C*R*‖v‖)
    (hj : let j := fun u => D.δ^2*D.m (ψ u)
          DifferentiableAt ℝ j x ∧ |j x| ≤ J ∧ ‖fderiv ℝ j x‖ ≤ J*R)
    (hc : let f := fun u => ∏ i ∈ Finset.range (k+1), D.cut i (ψ u,l)
          DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ C*R)
    (hw : DifferentiableAt ℝ W x) (he : ‖W x‖ ≤ E) (ht : ‖fderiv ℝ W x‖ ≤ C*E*R)
    (hη : |cutJet D.T D.P (decide (k=0)) (width D.δ D.e D.θ k)
      (D.pos k (ψ x,l)) (D.angle k (ψ x,l))| ≤ C*E*R) :
    |D.Z k (ψ x,l) - divergence (fun u => D.Y k (u,l)) (ψ x)| ≤ (7*C+2)*J*E*R := by
  let p := fun u => ∏ i ∈ Finset.range k, D.cut i (ψ u,l)
  let c := fun u => D.cut k (ψ u,l)
  let η := fun u => cutJet D.T D.P (decide (k=0)) (width D.δ D.e D.θ k)
    (D.pos k (ψ u,l)) (D.angle k (ψ u,l))
  have eq : (fun u => ∏ i ∈ Finset.range (k+1), D.cut i (ψ u,l)) = p*c := by
    funext u
    exact Finset.prod_range_succ _ _
  have hpc : |p x * c x| ≤ 1 := by
    change |(p*c) x| ≤ 1
    rw [← eq]
    exact prefix_le _ _ _
  dsimp only at hc
  rw [eq] at hc
  unfold weight at hf
  simp only [Finset.prod_range_succ] at hf
  have hη' : |p x * η x| ≤ C*E*R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (prefix_le D (ψ x,l) k)).trans hη
  rw [Z,ite_eq_left hl,weight,mul_assoc]
  exact correction_bound (ψ := ψ) (Z := fun u => D.Y k (u,l)) (Y := W)
    (j := fun u => D.δ^2*D.m (ψ u)) (p := p) (c := c) (η := η)
    hf hr hn hj.1 hc.1 hw hpc hj.2.1 hd hj.2.2 hc.2 he ht hη'

end Flows.Billiards3D.Front.Rotation.Transport.Disk

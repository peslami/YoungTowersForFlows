import Flows.Billiards3D.Fronts.FrontGrazing
import Flows.Billiards3D.Landing.HeirPartitionJacobian

/-! # Pulling a disk back to the original chart -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

open Angular
open scoped RealInnerProductSpace
variable {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h K : ℝ}

/-- Projected area density.
Divide the original density by the forward Jacobian. -/
def density (F : Plane) (ℓ : StdPair) (u : E2) := ℓ.ρ (inv F ℓ u) / area F ℓ u

/-- Planar weight read in the original chart.
The density in the denominator converts chart mass to plane area. -/
def pull (F : Plane) (ℓ : StdPair) (m : E2 → ℝ) (x : E2) :=
  m (project F ℓ x) / density F ℓ (project F ℓ x)

/-- Positive density on the plane. -/
theorem pos (a : Centered P ℓ F h) (hp : P.IsStdPair ℓ) (hu : u ∈ domain F ℓ) :
    0 < density F ℓ u :=
  div_pos (hp.ρ_pos _ (inv_mem hu).1) (zero_lt_one.trans_le (area_lower a hu))

/-- Change of variables for a single disk.
The formula applies to any test. Both sides use the same values on the disk. -/
theorem transfer (a : Centered P ℓ F h) (hp : P.IsStdPair ℓ) {m : E2 → ℝ}
    (hs : Function.support m ⊆ domain F ℓ) (g : E2 → ℝ) :
    (∫ x, pull F ℓ m x * g x ∂ℓ.chartMeas) =
      ∫ u, m u * g (inv F ℓ u) := by
  have he := hp.toIsGenStdPair
  have hm := he.continuousOn_ρ.aemeasurable (μ := volume) a.graph.isOpen.measurableSet
  rw [StdPair.chartMeas,integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have ht : ∀ u ∉ domain F ℓ, m u * g (inv F ℓ u) = 0 := by
    intro u hu
    rw [show m u = 0 from by_contra fun hx => hu (hs hx),zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ht,domain,
    integral_image_eq_integral_abs_det_fderiv_smul volume a.graph.isOpen.measurableSet
      (fun x hx => ((a.smooth hx).2.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      a.inverse.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem a.graph.isOpen.measurableSet] with x hx
  have hx' := hp.ρ_pos x hx
  simp only [pull,density,area,a.left hx,ENNReal.toReal_ofReal hx'.le,smul_eq_mul,jac]
  rw [div_div_eq_mul_div]
  field_simp

/-- Integrability of the pulled kernel. -/
theorem pull_integrable (a : Centered P ℓ F h) (hp : P.IsStdPair ℓ) {m : E2 → ℝ}
    (hs : Function.support m ⊆ domain F ℓ) (hm : UnitWeight m) :
    Integrable (pull F ℓ m) ℓ.chartMeas := by
  have he := transfer a hp hs (fun _ => 1)
  simp only [mul_one,hm.total] at he
  by_contra hne
  rw [integral_undef hne] at he
  exact zero_ne_one he

end Flows.Billiards3D.Front.Rotation.Partition

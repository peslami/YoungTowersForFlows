import Flows.Billiards3D.Rotation.SweepLines

/-! # Cancellation of the two normal components -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
variable (F : Plane)

/-- Exact change of variables for the free flight tube.
Integrate the positions against volume and the directions against
sphere area. Only the hemisphere facing the chosen normal is used. -/
theorem tube {f : E3 → E3 → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    (∫⁻ p in {p | 0 < ⟪F.N,p⟫}, ∫⁻ q, f q p ∂volume ∂area) =
      ∫⁻ v in ball (0:E2) 1, ∫⁻ s : ℝ, ∫⁻ u : E2, f (F.Q u+s • lift F v) (lift F v) := by
  let g := fun p : E3 => ∫⁻ s : ℝ, ∫⁻ u : E2, f (F.Q u+s • p) p
  have hg : Measurable g := by
    unfold g Plane.Q
    apply Measurable.lintegral_prod_right
    apply Measurable.lintegral_prod_right
    exact hf.comp (show Measurable (fun x : (E3 × ℝ) × E2 => (F.q + F.E x.2 + x.1.2 • x.1.1,x.1.1)) by fun_prop)
  change _ = ∫⁻ v in ball (0:E2) 1, g (lift F v)
  rw [← hemisphere F hg,← lintegral_indicator (show MeasurableSet {p | 0 < ⟪F.N,p⟫} from
    measurableSet_lt measurable_const (by fun_prop))]
  apply lintegral_congr
  intro p
  by_cases h : 0 < ⟪F.N,p⟫
  · rw [indicator_of_mem (show p ∈ {p | 0 < ⟪F.N,p⟫} from h)]
    exact lines F h (show Measurable (fun q => f q p) from hf.comp
      (measurable_id.prodMk measurable_const))
  · rw [indicator_of_notMem (show p ∉ {p | 0 < ⟪F.N,p⟫} from h),
      ENNReal.ofReal_of_nonpos (le_of_not_gt h),mul_zero]

end Flows.Billiards3D.Front.Rotation

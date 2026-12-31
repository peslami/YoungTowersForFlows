import Flows.Billiards3D.Transport.WeakStep

/-! # The correction contributes only at intermediate tilts -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
local notation "Label" => E2 × ℝ
variable {z : E2} {δ : ℝ}

/-- Removal of endpoint copies. -/
theorem interior_cost {F : Label × ℝ → ℝ} (hd : 0 < δ)
    (hi : Integrable F ((diskLabels z δ).prod volume))
    (hs : ∀ p s, F (p,s) ≠ 0 → p.2 ∈ Ioo (0:ℝ) 1) :
    Integrable F ((interiorLabels z δ).prod volume) ∧
    (∫ x, F x ∂(diskLabels z δ).prod volume) =
      ∫ x, F x ∂(interiorLabels z δ).prod volume := by
  let _ := plane_finite z hd
  let _ : SFinite (interiorLabels z δ) := by unfold interiorLabels; infer_instance
  let P := (planeLabels z δ).map (fun u => (u,(1:ℝ)))
  let N := (planeLabels z δ).map (fun u => (u,(0:ℝ)))
  have hr : diskLabels z δ = P + N + interiorLabels z δ := rfl
  rw [hr,Measure.add_prod] at hi ⊢
  refine ⟨hi.right_of_add_measure,?_⟩
  rw [integral_add_measure hi.left_of_add_measure hi.right_of_add_measure]
  suffices (∫ x, F x ∂(P+N).prod volume) = 0 by rw [this,zero_add]
  have h : ∀ᵐ p ∂(P+N), p.2 ∉ Ioo (0:ℝ) 1 := by
    have hm : MeasurableSet {p : Label | p.2 ∉ Ioo (0:ℝ) 1} :=
      (measurable_snd measurableSet_Ioo).compl
    apply ae_add_measure_iff.mpr
    constructor
    · apply (ae_map_iff (by fun_prop) hm).mpr
      simp
    · apply (ae_map_iff (by fun_prop) hm).mpr
      simp
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with x hx
  exact not_ne_iff.mp (mt (hs x.1 x.2) hx)

end Flows.Billiards3D.Front.Rotation.Transport

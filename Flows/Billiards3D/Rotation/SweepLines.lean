import Flows.Billiards3D.Rotation.SweepFrame

/-! # Sweeping a transverse plane along straight lines -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
variable (F : Plane)

/-- Scale the signed distance by the normal component. -/
theorem scale_dist {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s = (∫⁻ s, f (c*s)) * ENNReal.ofReal c := by
  conv_lhs => rw [← Real.smul_map_volume_mul_left hc.ne']
  rw [lintegral_smul_measure,lintegral_map hf (by fun_prop),smul_eq_mul,abs_of_pos hc,mul_comm]

/-- The positional Jacobian of a tilted line family. -/
theorem lines {p : E3} (hp : 0 < ⟪F.N,p⟫) {f : E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = (∫⁻ s : ℝ, ∫⁻ u : E2, f (F.Q u+s • p)) * ENNReal.ofReal ⟪F.N,p⟫ := by
  have he : (∫⁻ x, f x) = ∫⁻ t : ℝ, ∫⁻ u : E2, f (F.q+(F.E u+t • F.N)) := by
    rw [← lintegral_add_left_eq_self f F.q,← axial F,Section.Frame.axialVolume,
      lintegral_map (show Measurable (fun x => f (F.q+x)) by fun_prop) (frame F).axialMap.continuous.measurable,
      lintegral_prod_symm]
    · rfl
    · exact ((show Measurable (fun x => f (F.q+x)) by fun_prop).comp
        (frame F).axialMap.continuous.measurable).aemeasurable
  rw [he,scale_dist hp (f := fun t => ∫⁻ u : E2, f (F.q+(F.E u+t • F.N))) (by fun_prop)]
  congr 1
  apply lintegral_congr
  intro s
  rw [← lintegral_add_left_eq_self (fun u : E2 => f (F.q+(F.E u+(⟪F.N,p⟫*s) • F.N)))
    (s • dir F p)]
  refine lintegral_congr fun u => congrArg f ?_
  simp only [Plane.Q,map_add,map_smul]
  rw [real_inner_comm p F.N,mul_comm _ s,mul_smul]
  conv_rhs => rw [decompose F p,smul_add]
  abel

end Flows.Billiards3D.Front.Rotation

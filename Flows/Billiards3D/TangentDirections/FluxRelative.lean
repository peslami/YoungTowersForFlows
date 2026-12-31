import Flows.Billiards3D.Tangencies.FluxSlab
import Flows.Billiards3D.TangentDirections.Radial

/-! # Relative transverse coordinates on the line slab -/
open Set Billiard3D Real MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {T : Table} {w : Orbit T} {s : ℝ}
local notation "X" => E3 × E3

theorem centered_test {p : E3} (hp : ‖p‖ = 1) (v o : E3) (r : ℝ) :
    tanH o r (v + perpOp p o,p) = ‖perpOp p v‖^2 - r^2 := by
  have h : v + perpOp p o = v + o + (-⟪p,o⟫) • p := by
    rw [perpOp_apply,neg_smul]; abel
  rw [h,tanH_line hp]
  simp only [tanH,tanPerp,tanS,add_sub_cancel_right,perpOp_apply,real_inner_comm v p]

theorem tested_relative (hT : T.FiniteHorizon) (i : Fin T.k) (b : Label T) (s : ℝ)
    {U : Set X} (hU : MeasurableSet U) :
    lineMeasure (testedLines T i b s U) =
      ∫⁻ p, ∫⁻ v in Radial.shell p (T.radius b.1) s,
        (testedLines T i b s U).indicator (1 : X → ℝ≥0∞)
          (v + perpOp p (T.ctr b.1 b.2),p) ∂volume ∂area := by
  have hm := testedLines_meas hT i b s hU
  rw [← lintegral_indicator_one hm,lineMeasure,← lintegral_indicator measurableSet_lineSlab,
    lintegral_prod_symm' _ ((measurable_one.indicator hm).indicator measurableSet_lineSlab)]
  apply lintegral_congr_ae
  filter_upwards [ae_area] with p hp
  let o := T.ctr b.1 b.2
  have hs : MeasurableSet (Radial.shell p (T.radius b.1) s) := by
    simp only [Radial.shell,ofPred_and,perpOp_apply]
    apply MeasurableSet.inter
    · exact measurableSet_lt (by fun_prop) measurable_const
    · exact measurableSet_lt (by fun_prop) measurable_const
  rw [← lintegral_indicator hs]
  refine (lintegral_add_right_eq_self (μ := volume) (fun q : E3 =>
    lineSlab.indicator ((testedLines T i b s U).indicator (1 : X → ℝ≥0∞)) (q,p))
    (perpOp p o)).symm.trans ?_
  apply lintegral_congr
  intro v
  have he : (v + perpOp p o,p) ∈ lineSlab ↔ |⟪p,v⟫| < 1/2 := by
    change |⟪p,v + perpOp p o⟫| < 1/2 ↔ _
    rw [inner_add_right,← real_inner_comm p (perpOp p o),Pencil.orth hp,add_zero]
  by_cases ht : (v + perpOp p o,p) ∈ testedLines T i b s U
  · have h : |‖perpOp p v‖^2 - T.radius b.1^2| < s := by
      rw [← centered_test hp v o]; exact ht.2.2
    have eq : (v + perpOp p o,p) ∈ lineSlab ↔ v ∈ Radial.shell p (T.radius b.1) s :=
      he.trans (and_iff_left h).symm
    by_cases a : (v + perpOp p o,p) ∈ lineSlab
    · rw [indicator_of_mem a,indicator_of_mem (eq.mp a)]
    rw [indicator_of_notMem a,indicator_of_notMem (mt eq.mpr a)]
  by_cases a : (v + perpOp p o,p) ∈ lineSlab
  · rw [indicator_of_mem a,indicator_of_notMem ht]
    by_cases b' : v ∈ Radial.shell p (T.radius b.1) s
    · rw [indicator_of_mem b',indicator_of_notMem ht]
    rw [indicator_of_notMem b']
  rw [indicator_of_notMem a,indicator_of_notMem (show v ∉ Radial.shell p (T.radius b.1) s from
    fun h => a (he.mpr h.1))]

end Flows.Billiards3D.Section.Polygon
end

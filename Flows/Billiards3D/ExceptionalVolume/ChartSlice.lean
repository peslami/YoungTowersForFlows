import Flows.Billiards3D.FluxCharts.PencilSlice
import Flows.Billiards3D.ExceptionalVolume.Slice

/-! # The one-sheet estimate for subsets of a four-dimensional chart ball

Average the base point over translations by a short interval along the
angular axis. Translation invariance gives the exact volume times 2R.
The translated base points lie in a ball of radius 2R.
-/
open Billiard3D MeasureTheory Filter Set Metric
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Pencil
local notation "Z" => Plane × Plane
abbrev chartVolume := (volume : Measure Plane).prod (volume : Measure Plane)

def ballCoeff := chartVolume.real (ball 0 1)
def sliceConst := 16 * ballCoeff

theorem ballCoeff_pos : 0 < ballCoeff :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

theorem sliceConst_pos : 0 < sliceConst := mul_pos (by norm_num) ballCoeff_pos

theorem ball_volume (z : Z) {R : ℝ} (hR : 0 ≤ R) :
    chartVolume.real (ball z R) = R^4 * ballCoeff := by
  have hd : Module.finrank ℝ (Plane × Plane) = 4 := by simp [Module.finrank_prod,Plane]
  rw [measureReal_def,Measure.addHaar_ball _ _ hR,hd,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

variable {z : Z} {R b s : ℝ} {E : Set (Z)} {H : (Z) → ℝ}

private theorem cylinder (v : Z) (hR : 0 < R) (he : MeasurableSet E) :
    (chartVolume.prod volume).real {p : (Z) × ℝ | p.2 ∈ Icc (-R) R ∧ p.1 + p.2 • v ∈ E} =
      chartVolume.real E * (2*R) := by
  have hm : MeasurableSet {p : (Z) × ℝ | p.2 ∈ Icc (-R) R ∧ p.1 + p.2 • v ∈ E} :=
    (measurableSet_Icc.preimage measurable_snd).inter (he.preimage (by fun_prop))
  rw [measureReal_def,Measure.prod_apply_symm hm]
  have hf (t : ℝ) : chartVolume ((fun x => (x,t)) ⁻¹'
      {p : (Z) × ℝ | p.2 ∈ Icc (-R) R ∧ p.1 + p.2 • v ∈ E}) =
        (Icc (-R) R).indicator (fun _ => chartVolume E) t := by
    by_cases ht : t ∈ Icc (-R) R
    · rw [indicator_of_mem ht]
      simp only [preimage_ofPred_eq,ht,true_and]
      exact measure_preimage_add_right _ (t • v) E
    simp only [preimage_ofPred_eq,ht,false_and,indicator_of_notMem ht]
    simp
  simp_rw [hf]
  rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith),measureReal_def]
  ring

theorem chart_slice (i : Fin 2) (hR : 0 < R) (hb : 0 < b) (hs : 0 ≤ s)
    (he : MeasurableSet E)
    (hd : ∀ x ∈ ball z (3*R), DifferentiableAt ℝ H x ∧ b ≤ |fderiv ℝ H x (axis i)|)
    (ht : ∀ x ∈ E, x ∈ ball z R ∧ |H x| ≤ s) :
    chartVolume.real E ≤ sliceConst * R^3 * (s/b) := by
  have hax : ‖axis i‖ = 1 := by simp [axis,Prod.norm_def]
  have hnorm (t : ℝ) (h : t ∈ Icc (-R) R) : ‖t • axis i‖ ≤ R := by
    rw [norm_smul,hax,mul_one,Real.norm_eq_abs]
    exact abs_le.mpr h
  let A := {p : (Z) × ℝ | p.2 ∈ Icc (-R) R ∧ p.1 + p.2 • axis i ∈ E}
  have hm : MeasurableSet A := (measurableSet_Icc.preimage measurable_snd).inter
    (he.preimage (by fun_prop))
  have hu : (chartVolume.prod volume).real A ≤ chartVolume.real (ball z (2*R)) * (2*s/b) := by
    apply sheet_product (l := -R) (u := R) (H := fun y t => H (y+t • axis i))
      hb hs measurableSet_ball measure_ball_lt_top.ne hm
    · intro y hy t ht'
      have hx : y+t • axis i ∈ ball z (3*R) := by
        rw [mem_ball]
        refine (dist_triangle _ y _).trans_lt ?_
        rw [dist_self_add_left]
        linarith [hnorm t ht',mem_ball.mp hy]
      have ha : HasDerivAt (fun r : ℝ => y+r • axis i) (axis i) t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (axis i)).const_add y
      have hh := ((hd _ hx).1.hasFDerivAt.comp_hasDerivAt t ha).deriv
      exact (hd _ hx).2.trans_eq (congrArg abs hh.symm)
    intro y t h
    refine ⟨?_,h.1,(ht _ h.2).2⟩
    rw [mem_ball]
    refine (dist_triangle _ (y+t • axis i) _).trans_lt ?_
    rw [dist_self_add_right]
    linarith [hnorm t h.1,mem_ball.mp (ht (y+t • axis i) h.2).1]
  unfold A at hu
  rw [cylinder _ hR he,ball_volume z (by positivity)] at hu
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2*R)).mp
  exact hu.trans_eq (by unfold sliceConst; ring)

end Flows.Billiards3D.Section.Polygon.Pencil
end

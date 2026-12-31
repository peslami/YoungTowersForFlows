import Flows.Billiards3D.Rotation.SweepMass

/-! # The phase integral of a normalized periodic density -/

open Billiard3D Billiard3D.Table MeasureTheory Set
open Flows.Billiards3D.Motion Flows.Billiards3D.Volume
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
local notation "X" => E3 × E3
local notation "Λ" => Measure.prod (volume : Measure E3) area
variable {T : Table}

open Flows.Framework

/-- Unfold the normalized density against an arbitrary phase test. -/
theorem normalized_integral (hT : T.FiniteHorizon) {f : X → ℝ} (hm : Measurable f)
    (hf : ∀ x, 0 ≤ f x) (hs : ∀ x, f x ≠ 0 → x ∈ free T)
    (hd : ∀ x y, f x ≠ 0 → f y ≠ 0 → dist x y < 1)
    {g : Phase T → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, ENNReal.ofReal (sweepNormalized f p) * g p ∂vol hT) =
      ∫⁻ x, ENNReal.ofReal (f x) * g (Motion.project hT x) ∂Λ := by
  have hme (v) : Measurable (fun x => f (tshift v x)) :=
    hm.comp (show Measurable (tshift v) by unfold tshift; fun_prop)
  have hm' : Measurable (fun p : Phase T => ENNReal.ofReal (sweepNormalized f p) * g p) := by
    simp only [sweepNormalized,ENNReal.ofReal_mul ENNReal.toReal_nonneg,periodic_sum hf hd]
    exact (measurable_const.mul (Measurable.tsum fun v =>
      ((hme v).comp (lift_meas T)).ennreal_ofReal)).mul hg
  rw [vol,lintegral_map hm' (project_meas hT)]
  trans (mass T) * ∫⁻ x, ∑' v, ENNReal.ofReal (f (tshift v x)) * g (Motion.project hT (tshift v x))
    ∂flowVolume T
  · rw [← lintegral_const_mul (f := fun x => ∑' v, ENNReal.ofReal (f (tshift v x)) *
      g (Motion.project hT (tshift v x))) _ (Measurable.tsum fun v =>
      (hme v).ennreal_ofReal.mul (hg.comp ((project_meas hT).comp
        (show Measurable (tshift v) by unfold tshift; fun_prop))))]
    refine lintegral_congr_ae ?_
    filter_upwards [Volume.ae_free T] with x hx
    simp only [sweepNormalized,Motion.lift,project_val hT hx.2,rep_proj,project_shift]
    obtain ⟨v,hv⟩ := reduce_shift x
    rw [hv,periodic_shift,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (mass_bounds hT).2,periodic_sum hf hd,ENNReal.tsum_mul_right,mul_assoc]
  unfold flowVolume
  rw [Measure.prod_smul_right,Measure.prod_smul_left,lintegral_smul_measure,lintegral_smul_measure,
    smul_eq_mul,smul_eq_mul,← mul_assoc (area univ)⁻¹,mul_comm (area univ)⁻¹]
  have ha : area univ ≠ 0 := Measure.measure_univ_ne_zero.mpr area_ne_zero
  rw [← ENNReal.mul_inv (Or.inr (measure_ne_top area _)) (Or.inr ha),
    show volume.restrict (freeCell T) univ * area univ = mass T from rfl,
    ENNReal.mul_inv_cancel_left (mass_bounds hT).1 (mass_bounds hT).2]
  exact unfold_cell (f := fun x => ENNReal.ofReal (f x) * g (Motion.project hT x))
    (hm.ennreal_ofReal.mul (hg.comp (project_meas hT)))
    (fun x hx => hs x fun h => hx (by rw [h,ENNReal.ofReal_zero,zero_mul]))

end Flows.Billiards3D.Front.Rotation

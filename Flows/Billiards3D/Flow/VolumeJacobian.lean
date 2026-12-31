import Flows.Billiards3D.Flow.VolumeCube

/-! # VolumeJacobian -/

open Set Filter Topology MeasureTheory Metric Billiard3D Billiard3D.Table
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Volume
local notation "Ω" => E3 × E3
local notation "Λ" => Measure.prod (volume : Measure E3) area
variable {T : Table}

/-- Mean time. -/
def meanTime (T : Table) := ∫ x, T.tau1 x ∂T.mu

/-- Mean time. -/
theorem mean_time (hT : T.FiniteHorizon) :
    Integrable T.tau1 T.mu ∧ 0 < meanTime T := by
  have hu : T.mu univ = 1 := by
    rw [mu,smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (cell_ne_zero hT) cell_lt_top.ne
  have : IsFiniteMeasure T.mu := ⟨hu.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨c,hc⟩ := T.exists_tau1_le hT
  have hm : ∀ᵐ x ∂T.mu, x ∈ T.Omega :=
    ae_mu.mono fun _ hx => M_subset_Omega (MPos_subset_M hx)
  have hi : Integrable T.tau1 T.mu :=
    (integrable_const c).mono' measurable_tau1.aestronglyMeasurable (hm.mono fun x hx => by
      rw [Real.norm_eq_abs,abs_of_nonneg (T.tau1_nonneg x)]
      exact (hc x hx).2)
  refine ⟨hi,?_⟩
  obtain ⟨δ,hd⟩ := T.exists_gapBound hT
  have he : (∫ _ : Ω, δ ∂T.mu) ≤ meanTime T := integral_mono_ae (integrable_const _) hi (by
    filter_upwards [ae_mu,hm] with x hx h
    exact hd.le_tau1 hx (hc x h).1)
  apply lt_of_lt_of_le _ he
  simpa [Measure.real_def,hu] using hd.1

/-- Mean ratio. -/
theorem mean_ratio (hT : T.FiniteHorizon) :
    ENNReal.ofReal (meanTime T) = (T.cellMeasure univ)⁻¹ *
      (volume.restrict (freeCell T) univ * area univ) := by
  have he := cell_integral hT (measurable_const (a := (1 : ℝ≥0∞)))
  have hh : (fun x => sweep T ((fun _ => (1:ℝ≥0∞)) ∘ reduce) x) =
      fun x => ENNReal.ofReal (T.tau1 x) := by
    funext x
    simp [sweep,Real.volume_Ioo]
  rw [lintegral_const,one_mul,← univ_prod_univ,Measure.prod_prod] at he
  rw [meanTime,ofReal_integral_eq_lintegral_ofReal (mean_time hT).1
    (ae_of_all _ T.tau1_nonneg),mu,lintegral_smul_measure,smul_eq_mul,← he]
  exact congrArg (_ * ·) (lintegral_congr fun x => (congrFun hh x).symm)

/-- Normalized change of variables for volume. -/
theorem change_variables (hT : T.FiniteHorizon) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂flowVolume T) = (ENNReal.ofReal (meanTime T))⁻¹ *
      ∫⁻ x, ∫⁻ s in Ioo 0 (T.tau1 x), f (flight x s) ∂volume ∂T.mu := by
  have hn := cell_ne_zero hT
  have ht := (cell_lt_top (T := T)).ne
  have ha : area univ ≠ 0 := Measure.measure_univ_ne_zero.mpr area_ne_zero
  have hm : area univ ≠ ∞ := measure_ne_top area _
  change _ = _ * ∫⁻ x, sweep T (f ∘ reduce) x ∂T.mu
  rw [mu,lintegral_smul_measure,smul_eq_mul,cell_integral hT hf,mean_ratio hT,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr ht))
      (Or.inl (ENNReal.inv_ne_top.mpr hn)),inv_inv,ENNReal.mul_inv (Or.inr hm) (Or.inr ha)]
  unfold flowVolume
  rw [Measure.prod_smul_right,Measure.prod_smul_left,lintegral_smul_measure,
    lintegral_smul_measure,smul_eq_mul,smul_eq_mul,mul_comm (T.cellMeasure univ),
    mul_assoc _ (T.cellMeasure univ),ENNReal.mul_inv_cancel_left hn ht]
  ac_rfl

end Flows.Billiards3D.Volume

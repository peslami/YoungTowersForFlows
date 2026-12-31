module

public import Flows.Anosov.RelativeMotion.RelativeArcBand
public import Flows.Anosov.Visits.RelativeFlightVolume
public import Flows.Anosov.RelativeMotion.RelativeParameters
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # Integrating the spatial Jacobian in a flow box -/

@[expose] public section
open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {T : ℝ}

/-- Landing set.
Record the initial coordinates arriving in a specified core. -/
def landing (U W : Box A) (T : ℝ) : Set Coordinates :=
  closedBall 0 (2*U.r) ∩ (A.act T ∘ U.b.symm) ⁻¹' W.core

/-- Measurability of landing.
Use continuity within the chart target. -/
theorem landing_measurable (U W : Box A) (T : ℝ) :
    MeasurableSet (landing U W T) := by
  have ho := U.b.symm.isOpen_inter_preimage
    (W.open_core.preimage (A.spatial T).continuous)
  have he : landing U W T =
      closedBall 0 (2*U.r) ∩ (U.b.target ∩ U.b.symm ⁻¹' (A.act T ⁻¹' W.core)) := by
    ext z
    exact ⟨fun h => ⟨h.1,U.outer h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [he]
  exact measurableSet_closedBall.inter ho.measurableSet

/-- One target disk.
Apply change of variables with both volume densities. -/
theorem landing_integral (h : Reference A V) (U W : Box A) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ T : ℝ,
      (∫⁻ z in landing U W T, ENNReal.ofReal (h.jac T (U.b.symm z))) ≤ C := by
  obtain ⟨m,_,hm,hu⟩ := h.bounds U
  obtain ⟨_,K,_,hw⟩ := h.bounds W
  let D := ENNReal.ofReal (|K| / m)
  have hD : D ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨D * volume (closedBall (0:Coordinates) (2*W.r)),
    ENNReal.mul_lt_top hD.lt_top (isCompact_closedBall _ _).measure_lt_top,?_⟩
  intro T
  let F := flight A U.b W.b T
  let E := landing U W T
  have hs := landing_measurable U W T
  have ht (z : Coordinates) (hz : z ∈ E) : A.act T (U.b.symm z) ∈ W.outerBox := by
    have hh : A.act T (U.b.symm z) ∈ W.core := hz.2
    exact ⟨hh.1,ball_subset_closedBall (ball_subset_ball (by linarith [W.pos] : W.r ≤ 2*W.r) hh.2)⟩
  have he (z : Coordinates) (hz : z ∈ E) : z ∈ domain A U.b W.b T :=
    ⟨U.outer hz.1,(ht z hz).1⟩
  have hi : InjOn F E := fun x hx y hy hxy =>
    (reverse_flight (he x hx)).2.symm.trans
      ((congrArg (flight A W.b U.b (-T)) hxy).trans (reverse_flight (he y hy)).2)
  have hd (z : Coordinates) (hz : z ∈ E) : HasFDerivWithinAt F (fderiv ℝ F z) E z :=
    (flight_diff U.adapted W.adapted (he z hz)).hasFDerivAt.hasFDerivWithinAt
  calc
    _ ≤ ∫⁻ z in E, D * ENNReal.ofReal |(fderiv ℝ F z).det| := by
      apply setLIntegral_mono' hs
      intro z hz
      have hb : U.b.symm z ∈ U.outerBox := by
        refine ⟨U.b.map_target (he z hz).1,?_⟩
        change U.b (U.b.symm z) ∈ closedBall 0 (2*U.r)
        rw [U.b.right_inv (he z hz).1]
        exact hz.1
      have hl := (hu _ hb).1
      have hr := (hw _ (ht z hz)).2
      rw [density_eq,U.b.right_inv (he z hz).1] at hl
      rw [density_eq] at hr
      unfold D
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [div_mul_eq_mul_div,le_div_iff₀ hm]
      exact (mul_le_mul_of_nonneg_left hl (h.jac_pos T _).le).trans
        ((flight_volume h U.adapted W.adapted (he z hz)).le.trans
          ((mul_le_mul_of_nonneg_left (hr.trans (le_abs_self _)) (abs_nonneg _)).trans
            (mul_comm _ _).le))
    _ = D * volume (F '' E) := by
      have : Measure.IsAddHaarMeasure (volume : Measure Coordinates) :=
        show Measure.IsAddHaarMeasure
          (((volume : Measure ℝ).prod volume).prod volume : Measure Coordinates) from inferInstance
      rw [lintegral_const_mul' _ _ hD,lintegral_abs_det_fderiv_eq_addHaar_image volume hs hd hi]
    _ ≤ _ := by
      apply mul_le_mul_right
      exact measure_mono (image_subset_iff.mpr fun z hz => (ht z hz).2)

/-- Uniform integral.
Sum over the finite atlas. -/
theorem Parameters.box_integral (P : Parameters A) (h : Reference A V) (U : Box A) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ T : ℝ,
      (∫⁻ z in closedBall (0:Coordinates) (2*U.r),
        ENNReal.ofReal (h.jac T (U.b.symm z))) ≤ C := by
  choose C hC hI using fun W : P.s => landing_integral h U W.val
  refine ⟨∑ W, C W,ENNReal.sum_lt_top.mpr (fun W _ => hC W),?_⟩
  intro T
  have he : closedBall (0:Coordinates) (2*U.r) ⊆ ⋃ W : P.s, landing U W.val T := by
    intro z hz
    obtain ⟨W,hw,hz'⟩ := P.cover (A.act T (U.b.symm z))
    exact mem_iUnion.mpr ⟨⟨W,hw⟩,hz,hz'⟩
  refine (lintegral_mono_set he).trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [tsum_fintype]
  exact Finset.sum_le_sum fun W _ => hI W T

end Flows.Anosov.Relative

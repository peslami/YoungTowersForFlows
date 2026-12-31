module

public import Flows.Anosov.Records.RecordsVolumeChange
public import Flows.Anosov.Visits.VisitsSmoothDensity

/-! # Mean divergence and the choice of volume -/

@[expose] public section
open Set Filter MeasureTheory Real
noncomputable section
namespace Flows.Anosov.Records
open Flow Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V W : Volume M} [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]

/-- Integral of the logarithmic Jacobian.
Use the cocycle identity for negative times. -/
theorem log_integral (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (h : Reference A V) (hv : SmoothVolume.Smooth V) (t : ℝ) :
    (∫ x, log (h.jac t x) ∂μ) = t * ∫ x, divergence h x ∂μ := by
  obtain ⟨hd,K,hF⟩ := divergence_holder h (fun _ hb => hv.density h hb)
  have hc := hF.continuous one_pos
  have pos (s : ℝ) (hs : 0 < s) :
      (∫ x, log (h.jac s x) ∂μ) = s * ∫ x, divergence h x ∂μ := by
    rw [← mean_integral hp hc (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) hs,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [jac_exponential h hd hc,log_exp,mean,mul_inv_cancel_left₀ hs.ne']
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · have he (x : M) : log (h.jac t x) = -log (h.jac (-t) (A.act t x)) := by
      have ho := h.jac_add (-t) t x
      rw [neg_add_cancel,h.jac_zero] at ho
      exact eq_neg_of_add_eq_zero_right
        (by rw [← log_mul (h.jac_pos _ _).ne' (h.jac_pos _ _).ne',← ho,log_one])
    have hm : Measurable (fun y => log (h.jac (-t) y)) :=
      ((Relative.jac_continuous h _).log (fun _ => (h.jac_pos _ _).ne')).measurable
    simp_rw [he]
    rw [integral_neg,integral_time hp hm,pos _ (neg_pos.mpr ht),neg_mul,neg_neg]
  · simp [h.jac_zero]
  exact pos t ht

/-- Independence of the integrated logarithm.
Cancel the endpoint terms using invariance. -/
theorem log_independent (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (h : Reference A V) (g : Reference A W) (t : ℝ) :
    (∫ x, log (g.jac t x) ∂μ) = ∫ x, log (h.jac t x) ∂μ := by
  let := A.compact
  have hc : Continuous (fun y => log (volumeRatio V W y)) :=
    (ratio_continuous h g).log (fun y => (ratio_positive h g y).ne')
  have hj : Continuous (fun y => log (h.jac t y)) :=
    (Relative.jac_continuous h t).log (fun y => (h.jac_pos t y).ne')
  have hi : Integrable (fun y => log (volumeRatio V W y)) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht : Integrable (fun y => log (volumeRatio V W (A.act t y))) μ :=
    (hc.comp (A.spatial t).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh : Integrable (fun y => log (h.jac t y)) μ :=
    hj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : Integrable (fun y => log (volumeRatio V W (A.act t y)) - log (volumeRatio V W y)) μ :=
    ht.sub hi
  simp_rw [log_change h g]
  rw [integral_add hz hh,integral_sub ht hi,integral_time hp hc.measurable,
    sub_self,zero_add]

/-- Independence of the mean divergence.
Apply the integrated identities at time one. -/
theorem mean_independent (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (h : Reference A V) (g : Reference A W)
    (hv : SmoothVolume.Smooth V) (hw : SmoothVolume.Smooth W) :
    (∫ x, divergence g x ∂μ) = ∫ x, divergence h x ∂μ := by
  simpa only [log_integral hp h hv,log_integral hp g hw,one_mul] using
    log_independent hp h g 1

omit [MeasurableSpace M] [BorelSpace M] in
/-- Derivative of the volume ratio.
Read the change in divergence along the flow. -/
theorem change_derivative (h : Reference A V) (g : Reference A W)
    (hv : SmoothVolume.Smooth V) (hw : SmoothVolume.Smooth W) (t : ℝ) (x : M) :
    HasDerivAt (fun s => log (volumeRatio V W (A.act s x)))
      (divergence g (A.act t x) - divergence h (A.act t x)) t := by
  obtain ⟨hd,_⟩ := divergence_holder h (fun _ hb => hv.density h hb)
  obtain ⟨gd,_⟩ := divergence_holder g (fun _ hb => hw.density g hb)
  have ha := (derivative_jac g gd t x).sub (derivative_jac h hd t x)
  apply (ha.add_const (log (volumeRatio V W x))).congr_of_eventuallyEq
  filter_upwards with s
  change _ = log (g.jac s x) - log (h.jac s x) + log (volumeRatio V W x)
  rw [log_change h g,add_sub_cancel_right,sub_add_cancel]

end Flows.Anosov.Records

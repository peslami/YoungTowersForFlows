module

public import Flows.Anosov.Visits.VisitsLogDerivative

/-! # One-sided comparison for the positive part -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable {l g d : ℝ → ℝ} {T : ℝ}

/-- Positive part estimate.
Compare right derivatives on the positive set and use the sign condition at its boundary. -/
theorem positive_endpoint (hT : 0 ≤ T)
    (hd : ContinuousOn d (Ici 0)) (hg : Continuous g) (hp : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (hl : ContinuousOn l (Ici 0))
    (hz : ∀ t ∈ Icc 0 T, l t ≤ 0 → d t ≤ 0)
    (hb : ∀ t ∈ Ico 0 T, 0 < l t → ∃ b : ℝ,
      HasDerivWithinAt l b (Ici t) t ∧ max 0 (d t) ≤ b + g t) :
    (∫ s in (0:ℝ)..T, max 0 (d s)) ≤ max 0 (l T) + ∫ s in (0:ℝ)..T, g s := by
  let f := fun s => -(max 0 (l s))
  let H := fun s => g s - max 0 (d s)
  let P := fun t => ∫ s in (0:ℝ)..t, H s
  have hH : ContinuousOn H (Ici 0) := hg.continuousOn.sub ((continuousOn_const (c := (0:ℝ))).sup hd)
  have hi (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt P (H x) (Ici 0) x := by
    have he : Continuous (fun t : ℝ => H (max 0 t)) :=
      hH.comp_continuous (continuous_const.max continuous_id)
        (fun t => mem_Ici.mpr (le_max_left (0:ℝ) t))
    have hw := intervalIntegral.integral_hasDerivAt_right (he.intervalIntegrable 0 x)
      he.stronglyMeasurable.stronglyMeasurableAtFilter he.continuousAt
    rw [max_eq_right hx] at hw
    refine hw.hasDerivWithinAt.congr_of_mem ?_ (mem_Ici.mpr hx)
    intro t ht
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show 0 ≤ t from ht)] at hu
    simp only [max_eq_right hu.1]
  have hc : ContinuousOn P (Ici 0) := fun x hx => (hi x hx).continuousWithinAt
  have hf : ContinuousOn f (Icc 0 T) := ((continuousOn_const (c := (0:ℝ))).sup (hl.mono Icc_subset_Ici_self)).neg
  have ha : f 0 ≤ P 0 := by simp [P,f]
  have hh : f T ≤ P T := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary hf ha
      (hc.mono Icc_subset_Ici_self) (B' := H)
      (fun x hx => (hi x hx.1).mono (Ici_subset_Ici.mpr hx.1)) ?_ (right_mem_Icc.mpr hT)
    intro x hx r hr
    rcases le_or_gt (l x) 0 with he|he
    · have hs : 0 < r := by
        have hm := hp x (Ico_subset_Icc_self hx)
        simp only [H,max_eq_left (hz x (Ico_subset_Icc_self hx) he),sub_zero] at hr
        exact hm.trans_lt hr
      apply Eventually.frequently
      filter_upwards [self_mem_nhdsWithin] with z hz'
      rw [slope_def_field]
      refine lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg ?_ (sub_nonneg.mpr (le_of_lt hz'))) hs
      simp [f,max_eq_left he]
    obtain ⟨b,hb',he'⟩ := hb x hx he
    have hn : HasDerivWithinAt f (-b) (Ici x) x := by
      have hm : ∀ᶠ t in 𝓝[Ici x] x, 0 < l t :=
        hb'.continuousWithinAt.eventually (lt_mem_nhds he)
      refine hb'.neg.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hm] with t ht
        simp [f,max_eq_right ht.le]
      simp [f,max_eq_right he.le]
    apply hn.liminf_right_slope_le
    unfold H at hr
    linarith
  have hu := (((continuousOn_const (c := (0:ℝ))).sup hd).mono
    (show Icc 0 T ⊆ Ici (0:ℝ) from Icc_subset_Ici_self)).intervalIntegrable_of_Icc hT (μ := volume)
  unfold P H f at hh
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) hu] at hh
  linarith


end Flows.Anosov.Visits

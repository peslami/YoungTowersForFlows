module

public import Flows.Framework.Cancellation.InitialDepth

/-! # Cancellation over a height interval -/

@[expose] public section
open MeasureTheory Filter Set Function
namespace Flows.Framework
noncomputable section
variable {f : ℝ → ℝ} {b r K : ℝ}

/-- Height interval integral.
Keep the integral unnormalized until the two endpoint
contributions have been estimated. -/
def heightBlock (b : ℝ) (f : ℝ → ℝ) (s : ℝ) := ∫ v in Ioc 0 b, f (s+v)

/-- Height norm of an interval integral.
Integrate the square estimate over starting heights. -/
theorem HeightBound.block (hf : HeightBound f K) (hm : Measurable f) (hb : 0 < b) :
    HeightBound (heightBlock b f) (b*K) := by
  obtain ⟨hi,he⟩ := translated_square hb hm hf.2.1
  have hw : Measurable (heightBlock b f) :=
    (hm.comp (measurable_fst.add measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  refine HeightBound.majorize hw (hi.const_mul b) (fun s => ?_) (mul_nonneg hb.le hf.1) ?_
  · have hs := hf.2.1.comp_add_left s
    have ht : Measurable (fun v => f (s+v)) := hm.comp (measurable_const.add measurable_id)
    have hp := (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mpr hs
    have hu := (hp.locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_Icc (a := 0) (b := b))
    exact interval_square hb (hu.mono_set Ioc_subset_Icc_self) hs.integrableOn
  rw [integral_const_mul,he,← mul_assoc,← sq,mul_pow]
  exact mul_le_mul_of_nonneg_left hf.2.2 (sq_nonneg _)

/-- Endpoint identity.
The difference of two integrals of length b is the difference
of two integrals of length r. -/
theorem block_endpoints (hi : Integrable f) (hb : 0 < b) (hr : 0 < r) (s : ℝ) :
    heightBlock b (fun v => f v - f (v-r)) s =
      heightBlock r f (s+b-r) - heightBlock r f (s-r) := by
  have h (x y : ℝ) : IntervalIntegrable f volume x y := hi.intervalIntegrable
  unfold heightBlock
  simp only [show ∀ v : ℝ, s+v-r = s-r+v from fun v => by ring]
  rw [integral_sub (hi.comp_add_left s).restrict (hi.comp_add_left (s-r)).restrict]
  simp only [← intervalIntegral.integral_of_le hb.le,← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_comp_add_left,add_zero,sub_add_cancel]
  rw [show s-r+b = s+b-r by ring,sub_add_cancel]
  linarith [intervalIntegral.integral_add_adjacent_intervals (h (s-r) s) (h s (s+b)),
    intervalIntegral.integral_add_adjacent_intervals (h (s-r) (s+b-r)) (h (s+b-r) (s+b))]

/-- Cancellation bound.
Only the two endpoint intervals contribute to the height norm. -/
theorem HeightBound.endpoints (hf : HeightBound f K) (hm : Measurable f) (hi : Integrable f)
    (hb : 0 < b) (hr : 0 < r) :
    HeightBound (heightBlock b (fun v => f v - f (v-r))) (2*(r*K)) := by
  have hw : Measurable (heightBlock r f) :=
    (hm.comp (measurable_fst.add measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have ht := hf.block hm hr
  have hx (d : ℝ) : HeightBound (fun s => heightBlock r f (s-d)) (r*K) :=
    ht.translated (a := d) (Eventually.of_forall fun _ => rfl)
  have hy (d : ℝ) : Measurable (fun s => heightBlock r f (s-d)) :=
    hw.comp (measurable_id.sub measurable_const)
  have he := (hx (r-b)).difference (hx r) (hy _) (hy _)
  apply he.translated (a := 0)
  exact Eventually.of_forall fun s => by
    rw [block_endpoints hi hb hr,sub_zero,show s-(r-b) = s+b-r by ring]

/-- Translation of a height interval.
A change of origin translates the starting height by the same amount. -/
theorem block_shift (h : HeightBound (heightBlock b f) K) (t : ℝ) :
    HeightBound (heightBlock b (fun s => f (s+t))) K := by
  apply h.translated (a := -t)
  exact Eventually.of_forall fun s => by
    unfold heightBlock
    simp only [sub_neg_eq_add,add_right_comm s _ t]

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℝ → ℝ} {L : ℝ}

/-- Averaging interval estimates.
On each bounded interval the uniform height bound gives
integrability for the product measure. Interchange the two
integrals before taking the height norm of the mean. -/
theorem block_mean (hμ : μ univ = 1) (hm : Measurable (uncurry F))
    (hf : ∀ z, HeightBound (F z) K) (hh : ∀ z, HeightBound (heightBlock b (F z)) L) :
    HeightBound (heightBlock b (fun s => ∫ z, F z s ∂μ)) L := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  let ν := (volume : Measure ℝ).restrict (Ioc 0 b)
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hw : Measurable (uncurry (fun z => heightBlock b (F z))) := by
    have he : Measurable (fun p : (Z × ℝ) × ℝ => F p.1.1 (p.1.2+p.2)) :=
      hm.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).add measurable_snd))
    exact he.stronglyMeasurable.integral_prod_right' (ν := ν) |>.measurable
  apply (HeightBound.mean hμ hw hh).translated (a := 0)
  refine Eventually.of_forall fun s => ?_
  rw [sub_zero]
  have ht : Measurable (uncurry (fun z v => F z (s+v))) :=
    hm.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))
  have hs (z : Z) : HeightBound (fun v => F z (s+v)) K :=
    (hf z).translated (a := -s) (Eventually.of_forall fun v => by rw [sub_neg_eq_add,add_comm])
  have hi := (HeightBound.family_square hμ ht hs).1
  have hj : Integrable (fun p => F p.1 (s+p.2) ^ 2) (μ.prod ν) := by
    rw [show μ.prod ν = (μ.prod volume).restrict (univ ×ˢ Ioc 0 b) by
      rw [← Measure.prod_restrict,Measure.restrict_univ]]
    exact hi.restrict
  have hk := (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mpr hj
  exact (integral_integral_swap (f := fun z v => F z (s+v)) (hk.integrable (by norm_num))).symm

end
end Flows.Framework

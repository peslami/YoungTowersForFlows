module

public import Flows.Framework.Cancellation.BoxOrthogonality

/-! # Uniform bounds for differences of translates -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {f : ℝ → ℝ} {K L u : ℝ}

/-- Height and translate estimates.
The first bound controls the height norm. The second controls
the difference from every positive translate, linearly in its size. -/
def TranslateBounds (f : ℝ → ℝ) (K L : ℝ) : Prop :=
  HeightBound f K ∧ ∀ u : ℝ, 0 < u → HeightBound (fun s => f s - f (s+u)) (u*L)

namespace TranslateBounds

/-- Derivative criterion.
Integrate the derivative on each height interval and then
integrate the square estimate over all starting heights. -/
theorem of_derivative (hf : HeightBound f K) (hd : Differentiable ℝ f)
    (hk : HeightBound (deriv f) L) : TranslateBounds f K L := by
  refine ⟨hf,fun u hu => ?_⟩
  obtain ⟨hi,he⟩ := translated_square hu (measurable_deriv f) hk.2.1
  have ht := (hf.shift_sub hd.continuous.measurable (-u)).2.1
  simp only [sub_neg_eq_add] at ht
  refine ⟨mul_nonneg hu.le hk.1,ht,(integral_mono ht (hi.const_mul u) ?_).trans ?_⟩
  · intro s
    have hp := (memLp_two_iff_integrable_sq (measurable_deriv f).aestronglyMeasurable).mpr hk.2.1
    have hj := (hp.locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_Icc (a := s) (b := s+u))
    have ha : IntervalIntegrable (deriv f) volume s (s+u) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : s ≤ s+u)).mpr
        (hj.mono_set Ioc_subset_Icc_self)
    have eq : (∫ v in Ioc 0 u, deriv f (s+v)) = f (s+u) - f s := by
      rw [← intervalIntegral.integral_of_le hu.le,intervalIntegral.integral_comp_add_left,
        add_zero,intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) ha]
    have hs := hk.2.1.comp_add_left s
    have hm : Measurable (fun v => deriv f (s+v)) :=
      (measurable_deriv _).comp (measurable_const.add measurable_id)
    have hv := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hs
    have hw := (hv.locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_Icc (a := 0) (b := u))
    dsimp only
    rw [sub_sq_comm,← eq]
    exact interval_square hu (hw.mono_set Ioc_subset_Icc_self) hs.integrableOn
  rw [integral_const_mul,he,← mul_assoc,← sq,mul_pow]
  exact mul_le_mul_of_nonneg_left hk.2.2 (sq_nonneg _)

/-- Change of height origin.
Both estimates are invariant under a common translation. -/
theorem shift (h : TranslateBounds f K L) (t : ℝ) :
    TranslateBounds (fun s => f (s+t)) K L := by
  refine ⟨h.1.translated (a := -t) (Eventually.of_forall fun s => by simp),fun u hu => ?_⟩
  apply (h.2 u hu).translated (a := -t)
  exact Eventually.of_forall fun s => by simp [add_right_comm s u t]

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℝ → ℝ}

/-- Averages of translates.
At almost every height both sections are integrable. Subtract
inside the integral and apply the bound for normalized averages. -/
theorem mean (hμ : μ univ = 1) (hm : Measurable (uncurry F))
    (hb : ∀ z, TranslateBounds (F z) K L) :
    TranslateBounds (fun s => ∫ z, F z s ∂μ) K L := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  have hf := fun z => (hb z).1
  refine ⟨HeightBound.mean hμ hm hf,fun u hu => ?_⟩
  have ht : Measurable (uncurry (fun z s => F z (s+u))) :=
    hm.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))
  have hd : Measurable (uncurry (fun z s => F z s - F z (s+u))) := hm.sub ht
  have he := HeightBound.mean hμ hd (fun z => (hb z).2 u hu)
  have hi : ∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun z => F z s) μ := by
    filter_upwards [(HeightBound.family_square hμ hm hf).1.prod_left_ae] with s hs
    have h : Measurable (fun z => F z s) := hm.comp (measurable_id.prodMk measurable_const)
    exact ((memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr hs).integrable (by norm_num)
  apply he.translated (a := 0)
  filter_upwards [hi,(measurePreserving_add_right volume u).quasiMeasurePreserving.ae hi]
    with s hs ht'
  rw [sub_zero,integral_sub hs ht']

/-- Normalized difference.
Combine the uniform and linear bounds at the same scale. -/
theorem normalized (h : TranslateBounds f K L) (hm : Measurable f) (hu : 0 < u) (η : ℝ) :
    HeightBound (fun s => u ^ (-η) * (f s - f (s+u))) (u ^ (-η) * min (2*K) (u*L)) := by
  have ht := h.1.shift_sub hm (-u)
  simp only [sub_neg_eq_add] at ht
  have hb : HeightBound (fun s => f s - f (s+u)) (min (2*K) (u*L)) := by
    rcases le_total (2*K) (u*L) with hh|hh
    · rwa [min_eq_left hh]
    rw [min_eq_right hh]
    exact h.2 u hu
  exact hb.scale (by rw [abs_of_pos (Real.rpow_pos_of_pos hu _)])

end TranslateBounds
end
end Flows.Framework

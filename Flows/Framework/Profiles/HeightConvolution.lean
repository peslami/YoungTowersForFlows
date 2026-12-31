module

public import Flows.Framework.Profiles.TentDifferentiation

/-! # Height norm of a convolution with a signed kernel -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}
open Function
open scoped Topology ENNReal
variable {r Q : ℝ}

/-- Signed kernel estimate.
Normalize the absolute kernel to have integral one. Put the
sign and the original mass into the translated height functions
and use the square estimate for their mean. -/
theorem HeightBound.convolution (hf : HeightBound f K) (hm : Measurable f)
    (hg : Measurable g) (hi : Integrable g) (hl : 0 < L) (he : (∫ t, |g t|) = L) :
    HeightBound (fun s => ∫ t, g t * f (s-t)) (L*K) := by
  let w := fun t => |g t| / L
  let μ := volume.withDensity (fun t => ENNReal.ofReal (w t))
  have hw : Measurable w := (continuous_abs.measurable.comp hg).div_const L
  have hp (t) : 0 ≤ w t := div_nonneg (abs_nonneg _) hl.le
  have hμ : μ univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.abs.div_const L) (Eventually.of_forall hp),
      integral_div,he,div_self hl.ne',ENNReal.ofReal_one]
  let A := fun t => if 0 ≤ g t then L else -L
  have ha : Measurable A :=
    Measurable.ite (measurableSet_le measurable_const hg) measurable_const measurable_const
  have hb (t) : |A t| = L := by
    unfold A
    split <;> simp [abs_of_pos hl]
  have hc (t) : w t * A t = g t := by
    unfold w A
    split
    · rename_i ht
      rw [abs_of_nonneg ht,div_mul_cancel₀ _ hl.ne']
    · rename_i ht
      rw [abs_of_neg (lt_of_not_ge ht),mul_neg,div_mul_cancel₀ _ hl.ne',neg_neg]
  let F := fun t s => A t * f (s-t)
  have hF : Measurable (uncurry F) :=
    (ha.comp measurable_fst).mul (hm.comp (measurable_snd.sub measurable_fst))
  have ht (t : ℝ) : HeightBound (F t) (L*K) := by
    have hs : HeightBound (fun s => f (s-t)) K :=
      hf.translated (a := t) (Eventually.of_forall fun _ => rfl)
    exact hs.scale (a := A t) (by rw [hb])
  have h := HeightBound.mean hμ hF ht
  have hu (s : ℝ) : (∫ t, F t s ∂μ) = ∫ t, g t * f (s-t) := by
    rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul,F,← mul_assoc,hc]
  simp_rw [hu] at h
  exact h

/-- Height derivative of the triangular average.
The absolute derivative of the kernel has integral twice the
reciprocal width. -/
theorem tent_average_gradient (hr : 0 < r) (hm : Measurable f) (hi : Integrable f)
    (hf : HeightBound f K) :
    HeightBound (deriv (tentAverage r f)) (2/r*K) := by
  have he : deriv (tentAverage r f) = fun s => ∫ t, deriv (tent r) t * f (s-t) := by
    funext s
    rw [(tent_average_derivative hi r s).2.deriv,
      ← integral_sub_left_eq_self (fun t => deriv (tent r) (s-t) * f t) volume s]
    simp only [sub_sub_cancel]
  rw [he]
  exact hf.convolution hm (measurable_deriv _) (tent_derivative hr).1
    (by positivity) (tent_derivative hr).2

end
end Flows.Framework

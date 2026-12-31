module

public import Flows.Anosov.Passages.TransverseIntegrate

/-! # Marginals as weighted measures -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Transverse
variable {I J U V : Set ℝ} {β c C : ℝ} {H : ℝ × ℝ → ℝ}
    {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ]

/-- Identification by integrals.
Test the weight against all Borel subsets of the given interval. -/
theorem Weight.measure {D : Set ℝ} {f : ℝ → ℝ}
    (h : Weight D β f) (hβ : 0 < β) (hd : MeasurableSet D)
    (he : ∀ S ⊆ D, MeasurableSet S → ν.real S = ∫ x in S, f x ∂σ) :
    ν.restrict D = (σ.restrict D).withDensity (fun x => ENNReal.ofReal (f x)) := by
  ext S hs
  rw [← restrict_withDensity hd,Measure.restrict_apply hs,Measure.restrict_apply hs,
    withDensity_apply _ (hs.inter hd),← ofReal_measureReal,he _ inter_subset_right (hs.inter hd)]
  apply ofReal_integral_eq_lintegral_ofReal ((h.integrable σ hβ hd).mono_set inter_subset_right)
  filter_upwards [ae_restrict_mem (hs.inter hd)] with _ hx
  exact (h.pos hx.2).le

/-- Weighted marginal formulas.
Integrate the rectangle density in each order with the same normalization. -/
theorem Density.marginals [IsFiniteMeasure m] (h : Density m ν σ U V H c C)
    (hw : Weight (U ×ˢ V) β H) (hβ : 0 < β)
    (hi : I ⊆ U) (hj : J ⊆ V) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hu : 0 < ν.real I) (hv : 0 < σ.real J) :
    let p := m.real (I ×ˢ J)
    0 < p ∧
    (firstMarginal m I J U).restrict U =
      (ν.restrict U).withDensity (fun x => ENNReal.ofReal (firstWeight H σ J p x)) ∧
    (secondMarginal m I J V).restrict V =
      (σ.restrict V).withDensity (fun y => ENNReal.ofReal (secondWeight H ν I p y)) := by
  have hp := (mul_pos h.lower (mul_pos hu hv)).trans_le (h.rectangle hi hj hI hJ).1
  obtain ⟨ha,hb⟩ := hw.coordinates hβ hp hi hj hI hJ hu hv
  refine ⟨hp,ha.measure hβ hU ?_,hb.measure hβ hV ?_⟩
  · intro S hs hm
    rw [first_read _ _ _ hs hm,h.iterated hs hj hm hJ,div_eq_mul_inv]
    unfold firstWeight
    rw [integral_mul_const]
  intro S hs hm
  have hn := h.integrable.mono_set (prod_mono hi hs)
  rw [second_read _ _ _ hs hm,h.measure _ hi _ hs hI hm,div_eq_mul_inv]
  unfold secondWeight
  rw [integral_mul_const,← Measure.prod_restrict]
  rw [IntegrableOn,← Measure.prod_restrict] at hn
  rw [integral_prod_symm _ hn]

end Flows.Anosov.Transverse

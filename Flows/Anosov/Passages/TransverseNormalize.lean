module

public import Flows.Anosov.Passages.TransverseReweight

/-! # Hölder density relative to normalized marginals -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Transverse
variable {I J U V : Set ℝ} {β c C : ℝ} {H : ℝ × ℝ → ℝ}
    {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ}
    [IsFiniteMeasure ν] [IsFiniteMeasure σ]

/-- Density from the measure identity.
Recover the integral formula for each Borel rectangle. -/
theorem Weight.density (hw : Weight (U ×ˢ V) β H) (hβ : 0 < β)
    (hu : MeasurableSet U) (hv : MeasurableSet V)
    (he : m.restrict (U ×ˢ V) = ((ν.prod σ).restrict (U ×ˢ V)).withDensity
      (fun z => ENNReal.ofReal (H z))) :
    ∃ a b, Density m ν σ U V H a b := by
  have hi := hw.integrable (ν.prod σ) hβ (hu.prod hv)
  obtain ⟨a,b,_,ha,hb,_,hb',_⟩ := hw
  refine ⟨a,b,ha,hb,hb',hi,?_⟩
  intro D hd R hr hD hR
  have hs := hD.prod hR
  have ht := prod_mono hd hr
  have hp : 0 ≤ᵐ[(ν.prod σ).restrict (D ×ˢ R)] H := by
    filter_upwards [ae_restrict_mem hs] with z hz
    exact ha.le.trans (hb' z (ht hz)).1
  rw [← restrict_withDensity (hu.prod hv)] at he
  have hm := congrArg (fun ρ : Measure (ℝ × ℝ) => ρ (D ×ˢ R)) he
  rw [Measure.restrict_apply hs,Measure.restrict_apply hs,inter_eq_self_of_subset_left ht,
    withDensity_apply _ hs] at hm
  rw [measureReal_def,hm,← ofReal_integral_eq_lintegral_ofReal (hi.mono_set ht) hp,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hp)]

/-- Normalization of a transverse product.
Retain the exponent and two-sided bounds relative to the normalized marginals. -/
theorem Density.normalize [IsFiniteMeasure m] (h : Density m ν σ U V H c C)
    (hw : Weight (U ×ˢ V) β H) (hβ : 0 < β)
    (hi : I ⊆ U) (hj : J ⊆ V) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hu : 0 < ν.real I) (hv : 0 < σ.real J) :
    let p := m.real (I ×ˢ J)
    let F := reweight H (firstWeight H σ J p) (secondWeight H ν I p)
    (firstMarginal m I J U).real I = 1 ∧ (secondMarginal m I J V).real J = 1 ∧
    Weight (U ×ˢ V) β F ∧ ∃ a b,
      Density m (firstMarginal m I J U) (secondMarginal m I J V) U V F a b := by
  obtain ⟨hp,ha,hb⟩ := h.marginals hw hβ hi hj hI hJ hU hV hu hv
  obtain ⟨hf,hg⟩ := hw.coordinates hβ hp hi hj hI hJ hu hv
  have he := reweight_measure h hw hβ hU hV hf hg ha hb
  have hn := hw.reweight hβ hf hg
  obtain ⟨h₁,h₂⟩ := normalized hi hj hI hJ hp
  exact ⟨h₁,h₂,hn,hn.density hβ hU hV he⟩

end Flows.Anosov.Transverse

module

public import Flows.Anosov.Passages.TransverseReadWeights

/-! # Density after changing the two reference measures -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Transverse
variable {I J U V : Set ℝ} {β c C : ℝ} {H : ℝ × ℝ → ℝ}
    {m : Measure (ℝ × ℝ)} {ν σ ν' σ' : Measure ℝ} {f g : ℝ → ℝ}
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure ν'] [IsFiniteMeasure σ']

/-- Corrected product density.
Divide the original density by the two coordinate densities. -/
def reweight (H : ℝ × ℝ → ℝ) (f g : ℝ → ℝ) (z : ℝ × ℝ) :=
  H z * (f z.1 * g z.2)⁻¹

/-- Bounds after the change of density.
Use the product and reciprocal rules. -/
theorem Weight.reweight (h : Weight (U ×ˢ V) β H) (hβ : 0 < β)
    (hf : Weight U β f) (hg : Weight V β g) :
    Weight (U ×ˢ V) β (Transverse.reweight H f g) := by
  have ha : Weight (U ×ˢ V) β (f ∘ Prod.fst) :=
    hf.pull hβ (fun _ hz => hz.1) (fun x y => by rw [Prod.dist_eq]; exact le_max_left _ _)
  have hb : Weight (U ×ˢ V) β (g ∘ Prod.snd) :=
    hg.pull hβ (fun _ hz => hz.2) (fun x y => by rw [Prod.dist_eq]; exact le_max_right _ _)
  exact h.mul (ha.mul hb).inv

/-- Product of the two new measures.
Combine the coordinate densities in a single product. -/
theorem product_restrict (hβ : 0 < β) (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hf : Weight U β f) (hg : Weight V β g)
    (ha : ν'.restrict U = (ν.restrict U).withDensity (fun x => ENNReal.ofReal (f x)))
    (hb : σ'.restrict V = (σ.restrict V).withDensity (fun y => ENNReal.ofReal (g y))) :
    (ν'.prod σ').restrict (U ×ˢ V) = ((ν.prod σ).restrict (U ×ˢ V)).withDensity
      (fun z => ENNReal.ofReal (f z.1) * ENNReal.ofReal (g z.2)) := by
  rw [← Measure.prod_restrict,← Measure.prod_restrict,ha,hb]
  exact prod_withDensity₀ (hf.integrable ν hβ hu).aemeasurable.ennreal_ofReal
    (hg.integrable σ hβ hv).aemeasurable.ennreal_ofReal

/-- Cancellation of the coordinate factors.
Multiply by the corrected density to recover the original transverse measure. -/
theorem reweight_measure [IsFiniteMeasure m] (h : Density m ν σ U V H c C)
    (hw : Weight (U ×ˢ V) β H) (hβ : 0 < β) (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hf : Weight U β f) (hg : Weight V β g)
    (ha : ν'.restrict U = (ν.restrict U).withDensity (fun x => ENNReal.ofReal (f x)))
    (hb : σ'.restrict V = (σ.restrict V).withDensity (fun y => ENNReal.ofReal (g y))) :
    m.restrict (U ×ˢ V) = ((ν'.prod σ').restrict (U ×ˢ V)).withDensity
      (fun z => ENNReal.ofReal (reweight H f g z)) := by
  have hm := ((hw.reweight hβ hf hg).integrable (ν.prod σ) hβ (hu.prod hv)).aemeasurable
  have hm' : AEMeasurable (fun z : ℝ × ℝ => ENNReal.ofReal (f z.1) * ENNReal.ofReal (g z.2))
      ((ν.prod σ).restrict (U ×ˢ V)) := by
    rw [← Measure.prod_restrict]
    exact (hf.integrable ν hβ hu).aemeasurable.ennreal_ofReal.comp_fst.mul
      (hg.integrable σ hβ hv).aemeasurable.ennreal_ofReal.comp_snd
  rw [product_restrict hβ hu hv hf hg ha hb,h.restrict hu hv,restrict_withDensity (hu.prod hv),
    ← withDensity_mul₀ hm' hm.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (hu.prod hv)] with z hz
  have hp := hf.pos hz.1
  have hq := hg.pos hz.2
  rw [Pi.mul_apply,← ENNReal.ofReal_mul hp.le,← ENNReal.ofReal_mul (mul_pos hp hq).le,reweight]
  congr 1
  field_simp

end Flows.Anosov.Transverse

module

public import Flows.Anosov.Passages.TransverseBorel

/-! # Normalized coordinate marginals -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Transverse

/-- First marginal.
Divide the projection of the measure on the enlarged rectangle by the original mass. -/
def firstMarginal (m : Measure (ℝ × ℝ)) (I J U : Set ℝ) : Measure ℝ :=
  ENNReal.ofReal (m.real (I ×ˢ J))⁻¹ • (m.restrict (U ×ˢ J)).map Prod.fst

/-- Second marginal.
Enlarge the second interval before projecting to the second coordinate. -/
def secondMarginal (m : Measure (ℝ × ℝ)) (I J V : Set ℝ) : Measure ℝ :=
  ENNReal.ofReal (m.real (I ×ˢ J))⁻¹ • (m.restrict (I ×ˢ V)).map Prod.snd

variable {I J U V D R : Set ℝ} {m : Measure (ℝ × ℝ)}

/-- Finiteness of the first marginal.
Restrict and push forward the finite measure before scaling. -/
instance first_finite [IsFiniteMeasure m] : IsFiniteMeasure (firstMarginal m I J U) := by
  constructor
  rw [firstMarginal,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- Finiteness of the second marginal.
Use the finite restriction to the second enlarged rectangle. -/
instance second_finite [IsFiniteMeasure m] : IsFiniteMeasure (secondMarginal m I J V) := by
  constructor
  rw [secondMarginal,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- First marginal formula.
Evaluate the first projection on Borel subsets of the enlarged interval. -/
theorem first_read (m : Measure (ℝ × ℝ)) (I J : Set ℝ) (hd : D ⊆ U)
    (hm : MeasurableSet D) :
    (firstMarginal m I J U).real D = m.real (D ×ˢ J) / m.real (I ×ˢ J) := by
  have he : Prod.fst ⁻¹' D ∩ U ×ˢ J = D ×ˢ J :=
    Set.ext fun _ => and_congr_right fun hx => and_iff_right (hd hx)
  rw [firstMarginal,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (inv_nonneg.mpr measureReal_nonneg),measureReal_def (μ := Measure.map _ _),
    Measure.map_apply measurable_fst hm,Measure.restrict_apply (hm.preimage measurable_fst),
    he,div_eq_inv_mul]
  rfl

/-- Second marginal formula.
Evaluate the second projection on Borel subsets of the enlarged interval. -/
theorem second_read (m : Measure (ℝ × ℝ)) (I J : Set ℝ) (hr : R ⊆ V)
    (hm : MeasurableSet R) :
    (secondMarginal m I J V).real R = m.real (I ×ˢ R) / m.real (I ×ˢ J) := by
  have he : Prod.snd ⁻¹' R ∩ I ×ˢ V = I ×ˢ R := by
    ext z
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,hr h.2⟩⟩
  rw [secondMarginal,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (inv_nonneg.mpr measureReal_nonneg),measureReal_def (μ := Measure.map _ _),
    Measure.map_apply measurable_snd hm,Measure.restrict_apply (hm.preimage measurable_snd),
    he,div_eq_inv_mul]
  rfl

/-- Normalization.
The two original intervals each have mass one when the rectangle has positive mass. -/
theorem normalized (hi : I ⊆ U) (hj : J ⊆ V) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hp : 0 < m.real (I ×ˢ J)) :
    (firstMarginal m I J U).real I = 1 ∧ (secondMarginal m I J V).real J = 1 := by
  rw [first_read _ _ _ hi hI,second_read _ _ _ hj hJ,div_self hp.ne']
  exact ⟨rfl,rfl⟩

end Flows.Anosov.Transverse

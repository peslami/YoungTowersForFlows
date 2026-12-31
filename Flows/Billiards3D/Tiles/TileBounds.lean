import Flows.Billiards3D.Rectangles.Clauses

/-! # TileBounds -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {C : ℝ}

/-- Compare the normalized section measure of
a product with the two marginal measures from Q1. -/
theorem product_bound (h : A.Q1 H C) (hc : 1 ≤ C)
    {I : Set A.I} {J : Set A.J} (hi : MeasurableSet I) (hj : MeasurableSet J) :
    C⁻¹ * (A.first.real I * A.second.real J) ≤ A.mass.real (I ×ˢ J) ∧
    A.mass.real (I ×ˢ J) ≤ C * (A.first.real I * A.second.real J) := by
  obtain ⟨_,_,h₁,h₂,_,hh,hm,_⟩ := h
  have : IsFiniteMeasure A.first := ⟨by rw [h₁]; simp⟩
  have : IsFiniteMeasure A.second := ⟨by rw [h₂]; simp⟩
  have hp := zero_lt_one.trans_le hc
  have hu : A.mass (I ×ˢ J) ≤ ENNReal.ofReal C * (A.first I * A.second J) := by
    rw [hm,withDensity_apply _ (hi.prod hj),← Measure.prod_prod,← setLIntegral_const]
    exact lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hh x).2)
  have hl : ENNReal.ofReal (C⁻¹) * (A.first I * A.second J) ≤ A.mass (I ×ˢ J) := by
    rw [hm,withDensity_apply _ (hi.prod hj),← Measure.prod_prod,← setLIntegral_const]
    exact lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hh x).1)
  have hf : ENNReal.ofReal C * (A.first I * A.second J) ≠ ∞ := by finiteness
  have h₃ := ENNReal.toReal_mono hf hu
  have h₄ := ENNReal.toReal_mono (ne_top_of_le_ne_top hf hu) hl
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le)] at h₃ h₄
  exact ⟨h₄,h₃⟩

end Flows.Billiards3D.Section.Tiles

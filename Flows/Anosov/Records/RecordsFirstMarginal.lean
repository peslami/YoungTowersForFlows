module

public import Flows.Anosov.Records.RecordsDisplacements

/-! # Changing the reference measure on a cell -/

@[expose] public section
open Set Real Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Visits Transverse Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {δ ρ k C c E : ℝ}
    {V : Volume M} {v : Reference A V} {γ : ℝ → M} {Q : ArcCell} {N : ℕ}
    {ν σ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {m : Measure (ℝ × ℝ)} {a b : ℝ} {H : ℝ × ℝ → ℝ} {U W I J : Set ℝ}

/-- First marginal.
Use the relative density bounds to compare the normalized measures. -/
theorem CellTest.first (h : CellTest v δ ρ k C c E ν γ Q N)
    (g : Density m ν σ U W H a b) (hk : 0 < k) (hq : Q.labels ⊆ I)
    (hi : I ⊆ U) (hj : J ⊆ W) (hm : MeasurableSet I) (hn : MeasurableSet J)
    (hs : 0 < σ.real J) (hg : ContinuousOn γ Q.labels) :
    CellTest v δ ρ (k*(a/b)) C c E (firstMarginal m I J I) γ Q N := by
  obtain ⟨hp,ξ,hξ,ht,hb⟩ := h
  have hd : MeasurableSet Q.labels := measurableSet_Ico
  have hu := hq.trans hi
  have hp' : 0 < ν.real Q.labels := ENNReal.toReal_pos hp (measure_ne_top _ _)
  have hI := (g.relative hi hi hj hm hm hn (hp'.trans_le (measureReal_mono hq)) hs).1
  have hQ := (g.relative hu hu hj hd hd hn hp' hs).1
  refine ⟨?_,ξ,hξ,?_,hb⟩
  · have hr : 0 < (firstMarginal m I J I).real Q.labels := by
      rw [first_read m I J hq hd]
      exact div_pos hQ hI
    exact (ENNReal.toReal_pos_iff.mp hr).1.ne'
  intro S hS
  apply le_trans _ (ht S hS)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  have hm' := (A.spatial N).continuous.measurable hS
  obtain ⟨hD,h₂⟩ := arc_read ν hd hg hm'
  have hD' : γ ⁻¹' (A.act N ⁻¹' S) ∩ Q.labels ⊆ I := inter_subset_right.trans hq
  rw [(arc_read (firstMarginal m I J I) hd hg hm').2,h₂,first_read m I J hD' hD,
    first_read m I J hq hd,div_div_div_cancel_right₀ hI.ne']
  exact (mul_le_mul_of_nonneg_left
    (g.relative (hD'.trans hi) hu hj hD hd hn hp' hs).2.2
    (div_pos g.lower g.upper).le).trans_eq (by
      have ha := g.lower
      have hb' := g.upper
      field_simp)

end Flows.Anosov.Records

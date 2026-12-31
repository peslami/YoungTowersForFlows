module

public import Flows.Anosov.Visits.VisitsReferenceShort

/-! # Integrability after changing the time origin -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}


variable [MeasurableSpace M] [BorelSpace M] {χ : M → ℝ} {a ε ρ C : ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- Finite shifted integral.
Pass from a normalized estimate to an integral over the original arc. -/
theorem Visit.finite_shift (h : Visit χ) {D : Set ℝ} {γ : ℝ → M}
    (hγ : AEMeasurable γ (ν.restrict D)) (ht : 0 ≤ ρ)
    (hi : (∫⁻ p, weight A χ a ρ p ∂arcMeasure ν D γ) ≤ ENNReal.ofReal C)
    (t : ℝ) :
    (∫⁻ u in D, weight A χ a ρ (A.act t (γ u)) ∂ν) < ∞ := by
  by_cases hd : ν D = 0
  · simp [Measure.restrict_eq_zero.mpr hd]
  rw [arcMeasure,lintegral_smul_measure,smul_eq_mul,
    lintegral_map' (h.weight_measurable A a ρ).aemeasurable hγ] at hi
  have h₁ := mul_le_mul_right hi (ν D)
  rw [← mul_assoc,ENNReal.mul_inv_cancel hd (measure_ne_top _ _),one_mul] at h₁
  have h₂ : (∫⁻ u in D, weight A χ a ρ (γ u) ∂ν) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) h₁
  refine (lintegral_mono (g := fun u => ENNReal.ofReal (exp (2 * |t| * ρ)) *
    weight A χ a ρ (γ u)) ?_).trans_lt ?_
  · exact fun u => weight_compare (fun s _ => h.translate A s t (γ u)) a ht
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr h₂)

omit [IsFiniteMeasure ν] in
/-- Compact interval integral.
Use finitely many neighborhoods of the label interval. -/
theorem compact_integral {I : Set ℝ} (hi : IsCompact I) (f : ℝ → ℝ≥0∞)
    {l : ℝ} (hl : 0 < l) (h : ∀ x ∈ I, (∫⁻ u in ball x l, f u ∂ν) < ∞) :
    (∫⁻ u in I, f u ∂ν) < ∞ := by
  classical
  let D := fun x : I => ball x.val l
  have hs : I ⊆ ⋃ i, D i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hl⟩
  obtain ⟨s,ht⟩ := hi.elim_finite_subcover D (fun _ => isOpen_ball) hs
  have hb : I ⊆ ⋃ i : s, D i.val := by
    intro x hx
    obtain ⟨i,hi',hx'⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨i,hi'⟩,hx'⟩
  apply (lintegral_mono_set hb).trans_lt
  apply (lintegral_iUnion_le _ _).trans_lt
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ => h _ i.val.property

end Flows.Anosov.Visits

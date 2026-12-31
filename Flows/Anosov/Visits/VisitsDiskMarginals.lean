module

public import Flows.Anosov.Visits.TransverseMarginalComparison

/-! # Marginals on the smaller disk -/

@[expose] public section
open Set MeasureTheory Real Metric
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} [MeasurableSpace M] {μ : Measure M} {I J : Set ℝ}

/-- Subinterval powers.
Restrict interval estimates to a subset. -/
theorem interval_subset {ν : Measure ℝ} (h : IntervalBounds ν J) (hi : I ⊆ J) :
    IntervalBounds ν I := by
  obtain ⟨a,b,c,C,ha,hb,hc,hC,g⟩ := h
  exact ⟨a,b,c,C,ha,hb,hc,hC,
    fun D Q hd hq hs hq' => g D Q hd hq hs (hq'.trans hi)⟩

/-- For Lemma 12.5. Normalized disk marginals.
Verify unit mass, support and power bounds on both factors. -/
theorem MeasuredBox.disk_marginals (B : MeasuredBox μ U)
    (hi : I ⊆ labels U) (hj : J ⊆ labels U)
    (hm : MeasurableSet I) (hn : MeasurableSet J)
    (hp : 0 < B.ν.real I) (hq : 0 < B.σ.real J) :
    let ξ := firstMarginal B.m I J I
    let ζ := secondMarginal B.m I J J
    ξ univ = 1 ∧ ζ univ = 1 ∧ ξ I = 1 ∧ ζ J = 1 ∧
      (∀ᵐ x ∂ξ, x ∈ I) ∧ (∀ᵐ y ∂ζ, y ∈ J) ∧
      IntervalBounds ξ I ∧ IntervalBounds ζ J := by
  let := B.first
  let := B.second
  let := B.finite
  intro ξ ζ
  have g : Density B.m B.ν B.σ I J B.H B.c B.C := by
    refine ⟨B.density.lower,B.density.upper,
      fun z hz => B.density.bounds z (prod_mono hi hj hz),
      B.density.integrable.mono_set (prod_mono hi hj),?_⟩
    exact fun D hD R hR => B.density.measure D (hD.trans hi) R (hR.trans hj)
  obtain ⟨h₁,h₂⟩ := Equilibrium.compare_marginals g Subset.rfl Subset.rfl hm hn hp hq
  have hr := (B.density.relative hi hi hj hm hm hn hp hq).1
  obtain ⟨hr₁,hr₂⟩ := normalized Subset.rfl Subset.rfl hm hn hr
  have hξ : ξ univ = 1 := (B.first_bounds hi hj hm hn hp hq).1
  have hζ : ζ univ = 1 := by
    rw [show ζ = secondMarginal B.m I J J from rfl,secondMarginal,smul_apply,smul_eq_mul,
      Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ,Measure.restrict_apply
      MeasurableSet.univ,univ_inter,← ofReal_measureReal,← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ hr.ne',ENNReal.ofReal_one]
  have hI : ξ I = 1 := by rw [← ofReal_measureReal,hr₁,ENNReal.ofReal_one]
  have hJ : ζ J = 1 := by rw [← ofReal_measureReal,hr₂,ENNReal.ofReal_one]
  refine ⟨hξ,hζ,hI,hJ,?_,?_,h₁.bounds (interval_subset B.horizontal hi),
    h₂.bounds (interval_subset B.vertical hj)⟩
  · exact ae_iff.mpr (show ξ Iᶜ = 0 by rw [measure_compl hm (measure_ne_top _ _),hξ,hI,
      tsub_self])
  exact ae_iff.mpr (show ζ Jᶜ = 0 by rw [measure_compl hn (measure_ne_top _ _),hζ,hJ,
    tsub_self])

end Flows.Anosov.Visits

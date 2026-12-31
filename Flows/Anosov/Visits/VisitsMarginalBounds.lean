module

public import Flows.Anosov.Visits.VisitsReferenceWeights
public import Flows.Anosov.Passages.TransverseMarginals

/-! # The inner rectangle marginal -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}


variable [MeasurableSpace M] {μ : Measure M} {I J : Set ℝ}

/-- Marginal comparison.
Track the normalizing factor of the inner interval. -/
theorem MeasuredBox.first_bounds (B : MeasuredBox μ U)
    (hi : I ⊆ labels U) (hj : J ⊆ labels U)
    (hm : MeasurableSet I) (hn : MeasurableSet J)
    (hp : 0 < B.ν.real I) (hq : 0 < B.σ.real J) :
    let ξ := firstMarginal B.m I J I
    ξ univ = 1 ∧ ξ ≤ ENNReal.ofReal (B.C/B.c/B.ν.real I) • B.ν.restrict I ∧
      ∀ D ⊆ I, MeasurableSet D → B.ν.real D ≤ (B.C/B.c * B.ν.real I) * ξ.real D := by
  let := B.first
  let := B.second
  let := B.finite
  intro ξ
  have hc := B.density.lower
  have hC := B.density.upper
  have hr (D : Set ℝ) (hd : D ⊆ I) (hD : MeasurableSet D) :=
    B.density.relative (hd.trans hi) hi hj hD hm hn hp hq
  have hs (D : Set ℝ) (hD : MeasurableSet D) : ξ (D ∩ I) = ξ D := by
    have he : Prod.fst ⁻¹' (D ∩ I) ∩ I ×ˢ J = Prod.fst ⁻¹' D ∩ I ×ˢ J := by
      ext z
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩
    unfold ξ firstMarginal
    rw [smul_apply,smul_apply,Measure.map_apply measurable_fst (hD.inter hm),
      Measure.map_apply measurable_fst hD,Measure.restrict_apply ((hD.inter hm).preimage
        measurable_fst),Measure.restrict_apply (hD.preimage measurable_fst),he]
  refine ⟨?_,?_,?_⟩
  · have hu : ξ.real I = 1 := by
      rw [first_read _ _ _ Subset.rfl hm,div_self (hr _ Subset.rfl hm).1.ne']
    rw [← hs _ MeasurableSet.univ,univ_inter,← ofReal_measureReal,hu,ENNReal.ofReal_one]
  · apply Measure.le_iff.mpr
    intro D hD
    have hu : ξ.real (D ∩ I) ≤ B.C/B.c/B.ν.real I * B.ν.real (D ∩ I) := by
      rw [first_read _ _ _ inter_subset_right (hD.inter hm)]
      exact (hr _ inter_subset_right (hD.inter hm)).2.2.trans_eq (by ring)
    rw [← hs D hD,smul_apply,smul_eq_mul,Measure.restrict_apply hD]
    have he := ENNReal.ofReal_le_ofReal hu
    rwa [ENNReal.ofReal_mul (by positivity),ofReal_measureReal,ofReal_measureReal] at he
  intro D hd hD
  have hu : B.c/B.C * (B.ν.real D/B.ν.real I) ≤ ξ.real D := by
    rw [first_read _ _ _ hd hD]
    exact (hr _ hd hD).2.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ B.C/B.c*B.ν.real I))
  exact le_of_eq (by field_simp)

end Flows.Anosov.Visits

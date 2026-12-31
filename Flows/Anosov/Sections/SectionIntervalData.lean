module

public import Flows.Anosov.Sections.SectionIntervalBase
public import Flows.Anosov.Sections.SectionPointwiseDensity
public import Flows.Anosov.Visits.TransverseMarginalComparison

/-! # The transverse measure and its two marginals -/

@[expose] public section
open Set MeasureTheory Metric
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Transverse
open Equilibrium
variable {I J : Set ℝ} {m : Measure (ℝ × ℝ)} {β c C : ℝ}

/-- The two projected measures and their joint
measure on the closed intervals. The weight before division by
the disk mass represents the original transverse measure. -/
structure IntervalData (m : Measure (ℝ × ℝ)) (I J : Set ℝ) (β : ℝ) where
  ξ : Measure I
  η : Measure J
  ρ : Measure (I × J)
  W : ℝ × ℝ → ℝ
  pos : 0 < m.real (I ×ˢ J)
  weight : Weight (I ×ˢ J) β W
  bounds : IntervalBounds (firstMarginal m I J I) I
  first : MeasurePreserving Subtype.val ξ (firstMarginal m I J I)
  second : MeasurePreserving Subtype.val η (secondMarginal m I J J)
  unit : ρ univ = 1
  fst : MeasurePreserving Prod.fst ρ ξ
  snd : MeasurePreserving Prod.snd ρ η
  embed : MeasurePreserving (Prod.map (Subtype.val : I → ℝ) (Subtype.val : J → ℝ))
    (m (I ×ˢ J) • ρ) (m.restrict (I ×ˢ J))
  density : ρ = (ξ.prod η).withDensity fun z =>
    ENNReal.ofReal (W (z.1,z.2) / m.real (I ×ˢ J))
  margI : ∀ x : I, (∫ y : J, W (x,y) / m.real (I ×ˢ J) ∂η) = 1
  margJ : ∀ y : J, (∫ x : I, W (x,y) / m.real (I ×ˢ J) ∂ξ) = 1

/-- Construct the entire normalized base on the
interval subtypes from the unnormalized density. -/
theorem Density.interval_data [IsFiniteMeasure m] {ν σ : Measure ℝ}
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] {H : ℝ × ℝ → ℝ}
    (h : Density m ν σ I J H c C) (hw : Weight (I ×ˢ J) β H) (hβ : 0 < β)
    (hi : MeasurableSet I) (hj : MeasurableSet J)
    (hu : 0 < ν.real I) (hv : 0 < σ.real J) (hb : IntervalBounds ν I) :
    Nonempty (IntervalData m I J β) := by
  have hp := (mul_pos h.lower (mul_pos hu hv)).trans_le (h.rectangle Subset.rfl Subset.rfl hi hj).1
  have hn := (ENNReal.toReal_pos_iff.mp hp).1.ne'
  have hc := (compare_marginals h Subset.rfl Subset.rfl hi hj hu hv).1.bounds hb
  obtain ⟨_,_,hW,_,_,hd⟩ := h.normalize hw hβ Subset.rfl Subset.rfl hi hj hi hj hu hv
  have hf := hd.interval_base hi hj hn
  obtain ⟨ha,hb,hξ,hη,hρ⟩ := interval_projections hi hj hn hf
  obtain ⟨h₁,h₂⟩ := h.pointwise hw hβ hi hj hu hv
  exact ⟨_,_,_,_,hp,hW,hc,⟨measurable_subtype_coe,hξ⟩,⟨measurable_subtype_coe,hη⟩,
    hρ,ha,hb,hf,rfl,h₁,h₂⟩

/-- The two projections have mass one. The joint
density is measurable and has a uniform positive lower bound,
so its null sets are also null for the product measure. -/
theorem IntervalData.positive (B : IntervalData m I J β) (hβ : 0 < β) :
    let H := fun z : I × J => B.W (z.1,z.2) / m.real (I ×ˢ J)
    B.ξ univ = 1 ∧ B.η univ = 1 ∧ Measurable H ∧
      (∃ k > 0, ∀ z, k ≤ H z) ∧ B.ξ.prod B.η ≪ B.ρ := by
  intro H
  have hu := B.fst.measure_preimage MeasurableSet.univ.nullMeasurableSet
  have hv := B.snd.measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ,B.unit] at hu hv
  let f := Prod.map (Subtype.val : I → ℝ) (Subtype.val : J → ℝ)
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have hd (z) : f z ∈ I ×ˢ J := ⟨z.1.property,z.2.property⟩
  have hm : Measurable H :=
    ((B.weight.continuousOn hβ).comp_continuous hf hd).measurable.div_const _
  obtain ⟨a,b,C,ha,_,_,hw,_⟩ := B.weight
  have hp := div_pos ha B.pos
  have h (z) : a / m.real (I ×ˢ J) ≤ H z :=
    div_le_div_of_nonneg_right (hw _ (hd z)).1 B.pos.le
  refine ⟨hu.symm,hv.symm,hm,⟨_,hp,h⟩,?_⟩
  rw [B.density]
  exact withDensity_absolutelyContinuous' hm.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (hp.trans_le (h z))).ne')

end Flows.Anosov.Transverse

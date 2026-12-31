import Flows.Billiards3D.Towers.JoinSupport
import Flows.Billiards3D.Towers.JoinCommon

/-! # Product structure after restricting the future coordinate -/

open Set MeasureTheory Filter Billiard3D
open scoped ENNReal Classical
noncomputable section
namespace Flows.Billiards3D.Section.Block

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} (A : Block S) {H : A.I × A.J → ℝ} {L : ℝ}

/-- Full pasts for a property of full section measure.
The density is positive everywhere. Integrate first in the future coordinate. -/
theorem full_pasts (h₁ : A.Q1 H L) (hL : 0 < L)
    {P : A.I × A.J → Prop} (h : ∀ᵐ p ∂A.mass, P p) :
    ∃ D : Set A.J, MeasurableSet D ∧ (∀ᵐ y ∂A.second, y ∈ D) ∧
      ∀ y ∈ D, ∀ᵐ x ∂A.first, P (x,y) := by
  obtain ⟨_,_,hi,hj,hm,hb,he,_⟩ := h₁
  have : IsFiniteMeasure A.first := ⟨by rw [hi]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure A.second := ⟨by rw [hj]; exact ENNReal.one_lt_top⟩
  rw [he,ae_withDensity_iff hm.ennreal_ofReal] at h
  have hp : ∀ᵐ p ∂A.first.prod A.second, P p := by
    filter_upwards [h] with p hp
    exact hp (ENNReal.ofReal_pos.mpr ((inv_pos.mpr hL).trans_le (hb p).1)).ne'
  have hs : ∀ᵐ p ∂A.second.prod A.first, P p.swap :=
    ae_of_ae_map measurable_swap.aemeasurable (by rw [Measure.prod_swap]; exact hp)
  obtain ⟨D,hd,hd',hh⟩ := (Measure.ae_ae_of_ae_prod hs).exists_measurable_mem
  exact ⟨D,hd',hd,hh⟩

variable [MetricSpace A.I] [BorelSpace A.I] [SecondCountableTopology A.I]

/-- Inclusion and normalized density on the restricted product. -/
def includePair := Prod.map (Subtype.val : A.first.support → A.I) (id : A.J → A.J)

/-- Retained. -/
def retained (H : A.I × A.J → ℝ) :=
  ((Support.core A.first).prod A.second).withDensity
    (fun p => ENNReal.ofReal (H (A.includePair p)))

omit [SecondCountableTopology A.I] in
/-- Include meas. -/
theorem include_meas : MeasurableEmbedding A.includePair :=
  (Support.embedded A.first).prodMap MeasurableEmbedding.id

/-- The restricted product recovers the section measure. -/
theorem include_mass (h₁ : A.Q1 H L) : MeasurePreserving A.includePair (A.retained H) A.mass := by
  obtain ⟨_,_,hi,hj,hm,_,he,_⟩ := h₁
  have : IsFiniteMeasure (Support.core A.first) :=
    ⟨by rw [Support.core_univ,hi]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure A.second := ⟨by rw [hj]; exact ENNReal.one_lt_top⟩
  have hh := Support.density ((Support.inclusion A.first).prod (MeasurePreserving.id A.second))
    hm.ennreal_ofReal
  exact ⟨A.include_meas.measurable,hh.map_eq.trans he.symm⟩

/-- Both marginal normalizations hold everywhere. -/
theorem retained_marginals (h₁ : A.Q1 H L) :
    (∀ x : A.first.support, (∫ y, H (x,y) ∂A.second) = 1) ∧
    (∀ y, (∫ x : A.first.support, H (x,y) ∂Support.core A.first) = 1) := by
  obtain ⟨_,_,_,_,_,_,_,hi,hj⟩ := h₁
  exact ⟨fun x => hi x,fun y =>
    ((Support.inclusion A.first).integral_comp (Support.embedded A.first)
      (fun x => H (x,y))).trans (hj y)⟩

end Flows.Billiards3D.Section.Block

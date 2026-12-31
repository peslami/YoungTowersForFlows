module

public import Flows.Framework.Sections.SectionWordLower
public import Flows.Framework.Suspension.RectangleStructure

/-! # Integrability and identification of the induced phase measure -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical
noncomputable section
namespace Flows.Framework
variable {S X Y : Type*} [MeasurableSpace S]

namespace SectionAgreement
variable {A : SectionAgreement S}

namespace Product
variable {D : A.Product X Y} {f : S → S} {n : ℕ}
    {x z u w : X} {y v y' v' : Y}
variable [MeasurableSpace X] [MeasurableSpace Y] {i : ℕ × ℕ}
    {μ : Measure S} {ν : Measure X} {m : Measure Y}
open Filter Topology
open scoped ENNReal
variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    {M : Type*} [MeasurableSpace M] {ψ : BorelFlow M} {P : SectionMap ψ S}
namespace Kept
variable (k : D.Kept P.f ν) (h : D.Equivalent μ ν m)
open Tower
variable (H : Alignment (k.chart h).rectangle) [IsFiniteMeasure μ]

/-- Integrable signed clock. The original return
time is integrable by inducing. Both endpoint corrections are bounded. -/
theorem integrable (hs : MeasurePreserving P.f μ μ)
    (hv : ∀ᵐ p ∂μ, ∃ j : ℕ, P.f^[j] p ∈ range D.point)
    (hp : μ (range D.point) ≠ 0) (ht : Integrable P.τ μ) :
    Integrable H.timeS ((k.chart h).normalized μ).fst := by
  have hh := k.inducing h hs hv
  have hp' : μ (range (k.chart h).point) ≠ 0 := by rwa [k.mass_chart h]
  let _ : IsFiniteMeasure ((k.chart h).normalized μ) :=
    ⟨by rw [(k.chart h).normalized_mass hp']; exact ENNReal.one_lt_top⟩
  have ha : Integrable H.A ((k.chart h).normalized μ) :=
    Integrable.of_bound H.measurable_offsets.1.aestronglyMeasurable H.K
      (Eventually.of_forall fun p => (H.bounds p).1)
  have hi := (k.chart h).integrable_time hp' hh ht
  have hj := ((k.chart h).normalized_invariant hh).integrable_comp_of_integrable ha
  apply (integrable_map_measure H.clocks.1.aestronglyMeasurable measurable_fst.aemeasurable).mpr
  apply ((hi.add hj).sub ha).congr
  filter_upwards [(k.chart h).normalized_cover (fun i => (k.back_borel i).measurableSet_range)
    (k.section_cover h)] with p h'
  obtain ⟨i,hi⟩ := h'
  exact (H.formulas i p.1 hi p.2).1.symm

/-- Uniqueness by the rectangle formula. Apply the
formula to Borel indicators and use the exact future marginal for the
normalizing factor. -/
theorem identify (hs : MeasurePreserving P.f μ μ)
    (hv : ∀ᵐ p ∂μ, ∃ j : ℕ, P.f^[j] p ∈ range D.point)
    (hp : μ (range D.point) ≠ 0) (ht : Integrable P.τ μ) (hτ : ∀ p, 0 ≤ P.τ p)
    (hm : P.phase μ univ = 1) {σ : Measure M} (hσ : σ univ = 1)
    (hf : MeasurePreserving Prod.fst ((k.chart h).normalized μ)
      (ν.comap (Subtype.val : ν.support → X)))
    (he : ∀ (g : M → ℝ) (L : ℝ), Measurable g → (∀ p, |g p| ≤ L) →
      (∫ x, g x ∂σ) =
        (∫ x, H.timeS x ∂ν.comap Subtype.val)⁻¹ *
          ∫ p, ψ.segment g (H.stable p) (H.timeS p.1) ∂(k.chart h).normalized μ) :
    σ = P.phase μ := by
  let _ : IsFiniteMeasure (P.phase μ) := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure σ := ⟨hσ.trans_lt ENNReal.one_lt_top⟩
  ext U hu
  have hb (p : M) : |U.indicator (1 : M → ℝ) p| ≤ 1 := by
    by_cases h : p ∈ U <;> simp [h]
  have hj := he _ 1 (measurable_one.indicator hu) hb
  have hk := k.phase h hs hv hp H ht (Eventually.of_forall hτ)
    (measurable_one.indicator hu) hb
  rw [← hf.map_eq,integral_map hf.measurable.aemeasurable H.clocks.1.aestronglyMeasurable] at hj
  rw [integral_indicator_one hu] at hj hk
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (hj.trans hk.symm)

end Kept
end Product
end SectionAgreement
end Flows.Framework

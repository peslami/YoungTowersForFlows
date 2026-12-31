module

public import Flows.Anosov.Visits.VisitsGeometricArcs
public import Flows.Anosov.Records.RecordsTerminalLabels

/-! # Uniform terminal estimates on the initial unstable label interval -/

@[expose] public section
noncomputable section
namespace Flows.Anosov.Visits

section
open Set MeasureTheory Real
open scoped ENNReal
open Flows.Anosov.Flow Relative Records Transverse
open Passage (Reference Volume chartDensity)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {P : Parameters A} {V : Volume M} {l δ : ℝ}

/-- Signed estimates and the full geometric transfer.
The terminal integral uses the marginal normalized on the assigned
interval before the flow. The exponent and constants precede the
choice of the covered arc and the expansion time. -/
theorem segment_jacobian (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V)
    (hv : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hm : Regime (∫ x, divergence v x ∂μ) δ) (hl : 0 < l) :
    let F := signed (divergence v) δ true
    ∃ ρ D d E C : ℝ, ρ ∈ Ioo (0:ℝ) 1 ∧ 0 < D ∧ 0 < d ∧ 0 < E ∧ 0 < C ∧
      (∀ ξ, GeometricArcs B l ξ →
        (∀ a : Bool, a = true ∨ (∫ x, divergence v x ∂μ) = 0 → ∀ t : ℝ, 0 ≤ t →
          (∫⁻ x, ENNReal.ofReal ((exp (-δ*t) * (if a then v.jac t x else (v.jac t x)⁻¹))^ρ)
            ∂ξ) ≤ ENNReal.ofReal (D * exp (-d*t))) ∧
        (∫⁻ x, (improper A F x)^ρ ∂ξ) ≤ ENNReal.ofReal E ∧
        ∀ᵐ x ∂ξ, improper A F x < ∞) ∧
      ∀ U (hU : U ∈ P.s) W (_hW : W ∈ P.s) T S r r' p,
        A.hasArcLength r S → S ⊆ U.outerBox → 0 < r → p ∈ S →
        A.hasArcLength r' (A.act T '' S) → A.act T '' S ⊆ W.outerBox → l ≤ r' →
        (W.b (A.act T p)).1.2 ∈ interior (labels W) →
        let I := projection U '' S
        let ν := (B U hU).ν
        ∀ Q : Set ℝ, interior I ⊆ Q → Q ⊆ I → MeasurableSet Q →
        let νI := (ν Q)⁻¹ • ν.restrict Q
        νI Q = 1 ∧
          (∫⁻ u, (improper A F (A.act T (segmentMap U p u)))^ρ ∂νI) ≤ ENNReal.ofReal C := by
  intro F
  obtain ⟨k,hk,hk'⟩ := atlas_ratio B
  obtain ⟨j,hj,H,_,hga⟩ := geometric_arcs B hl 0
  obtain ⟨ρ,D,d,E,hρ,hD,hd,hE,h⟩ := atlas_jacobian B hp he hμ v hv hm hj.1 H
  refine ⟨ρ,D,d,E,k⁻¹*E,hρ,hD,hd,hE,by positivity,fun ξ hξ => h ξ (hga ξ hξ),?_⟩
  intro U hU W hW T S r r' p h₁ hs hr h₀ h₂ hw hr' hz I ν Q h₁' h₂' hQ νI
  let ξ := segmentMeasure W (B W hW).ν (A.act T '' S) (A.act T p)
  have hpt := mem_image_of_mem (A.act T) h₀
  have hξ : GeometricArcs B l ξ := Or.inr ⟨W,hW,_,hw,_,hr',h₂,_,hpt,rfl⟩
  have : IsFiniteMeasure ξ := ⟨(segment_mass (B W hW) h₂ hw hpt
    (hl.trans_le hr')).1.trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure ν := (B U hU).first
  have hm := projection_positive (B U hU) h₁ hs hr
  have hn : ν I ≠ 0 := fun he => hm.ne' (by change ν.real I = 0; rw [Measure.real,he,ENNReal.toReal_zero])
  obtain ⟨hi,ho,hsub,hg,_⟩ := segment_labels h₁ hs h₀
  have hc := segment_comparison (B U hU) (B W hW) (hp T) h₁ hs hr h₀ h₂ hw hz
  have ht (E) (hE : MeasurableSet E) :
      k * (segmentMeasure U ν S p).real (A.act T ⁻¹' E) ≤ ξ.real E :=
    (mul_le_mul_of_nonneg_right (hk' U hU W hW) measureReal_nonneg).trans (hc E hE).2
  obtain ⟨_,H,hF⟩ := divergence_holder v hv
  have hc' : Continuous F := (signed_holder hF δ true).continuous one_pos
  obtain ⟨heq,hrq⟩ := assigned_interval (B U hU) hi ho ⟨_,mem_image_of_mem _ h₀⟩ hsub h₁' h₂'
  change ν Q = ν I at heq
  change ν.restrict Q = ν.restrict I at hrq
  constructor
  · unfold νI
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply hQ,inter_self,heq]
    exact ENNReal.inv_mul_cancel hn (measure_ne_top ν _)
  unfold νI
  rw [heq,hrq]
  exact terminal_labels hn (hg.aemeasurable hi.measurableSet) hk ht
    ((improper_measurable A hc').pow_const ρ) (h ξ (hga ξ hξ)).2.1

end

section
open Set MeasureTheory Real
open scoped ENNReal
open Flows.Anosov.Flow Relative Records Transverse
open Passage (Reference Volume chartDensity)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {P : Parameters A} {V : Volume M} {δ : ℝ}

/-- Signed estimates and transfer for every short terminal arc.
The terminal integral uses the marginal normalized on the assigned
interval before the flow. The exponent and constants precede the
choice of the covered arc and the expansion time. -/
theorem short_jacobian (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V)
    (hv : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hm : Regime (∫ x, divergence v x ∂μ) δ) :
    ∃ L > 0, ∀ l > 0,
    let F := signed (divergence v) δ true
    ∃ ρ D d E C : ℝ, ρ ∈ Ioo (0:ℝ) 1 ∧ 0 < D ∧ 0 < d ∧ 0 < E ∧ 0 < C ∧
      (∀ ξ, GeometricArcs B l ξ →
        (∀ a : Bool, a = true ∨ (∫ x, divergence v x ∂μ) = 0 → ∀ t : ℝ, 0 ≤ t →
          (∫⁻ x, ENNReal.ofReal ((exp (-δ*t) * (if a then v.jac t x else (v.jac t x)⁻¹))^ρ)
            ∂ξ) ≤ ENNReal.ofReal (D * exp (-d*t))) ∧
        (∫⁻ x, (improper A F x)^ρ ∂ξ) ≤ ENNReal.ofReal E ∧
        ∀ᵐ x ∂ξ, improper A F x < ∞) ∧
      ∀ U (hU : U ∈ P.s) T S r r' p,
        A.hasArcLength r S → S ⊆ U.outerBox → p ∈ S →
        A.hasArcLength r' (A.act T '' S) → r' ∈ Icc l L →
        let I := projection U '' S
        let ν := (B U hU).ν
        ∀ Q : Set ℝ, interior I ⊆ Q → Q ⊆ I → MeasurableSet Q →
        let νI := (ν Q)⁻¹ • ν.restrict Q
        νI Q = 1 ∧
          (∫⁻ u, (improper A F (A.act T (segmentMap U p u)))^ρ ∂νI) ≤ ENNReal.ofReal C := by
  obtain ⟨L,hL,hc⟩ := cover_core P.cover
  refine ⟨L,hL,?_⟩
  intro l hl F
  obtain ⟨ρ,D,d,E,C,hρ,hD,hd,hE,hC,h,h'⟩ := segment_jacobian B hp he hμ v hv hm hl
  refine ⟨ρ,D,d,E,C,hρ,hD,hd,hE,hC,h,?_⟩
  intro U hU T S r r' p h₀ hs h₁ h₂ hr'
  obtain ⟨W,hW,hw⟩ := hc _ _ h₂ hr'.2
  have hm := hw.trans (W.core_inner.trans W.inner_outer)
  have hz := core_label (hw (mem_image_of_mem _ h₁))
  exact h' U hU W hW T S r r' p h₀ hs (segment_pos h₀) h₁ h₂ hm hr'.1 hz

end

end Flows.Anosov.Visits

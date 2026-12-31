module

public import Flows.Anosov.Orientation.OrientationCorrelation

/-! # Reduction to a mixing Anosov flow on an oriented manifold -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
  [MeasurableSpace M] [BorelSpace M] {A : Flow M} {φ : M → ℝ} {μ : Measure M}

/-- For Lemma 11.4. Orientation cover.
Lift the equilibrium measure with equal weights and retain the flow and correlation estimates. -/
theorem orientation_cover (ha : ¬ A.Oriented) (ht : A.TopMixing) (he : A.Equilibrium φ μ) :
    ∃ (N : Type) (_ : MetricSpace N) (_ : ChartedSpace Space N)
      (_ : MeasurableSpace N) (_ : BorelSpace N) (B : Flow N)
      (p : Double M N) (ν : Measure N),
        B.Oriented ∧ p.Short ∧ p.Lifts A B ∧ B.TopMixing ∧
        B.pressure (φ ∘ p.proj) = A.pressure φ ∧
        B.Equilibrium (φ ∘ p.proj) ν ∧ MeasurePreserving p.proj ν μ ∧
        (∀ s : p.Section, ν = s.lift μ) ∧
        (Measure.IsOpenPosMeasure μ → Measure.IsOpenPosMeasure ν) ∧
        (∀ (𝕜 : Type) [RCLike 𝕜], B.ExponentialMixing ν 𝕜 → A.ExponentialMixing μ 𝕜) := by
  obtain ⟨N,m,c,B,p,hB,hp,h⟩ := orientation_double ha
  let := borel N
  let : BorelSpace N := ⟨rfl⟩
  let := A.compact
  let := B.compact
  obtain ⟨s⟩ := p.has_section
  obtain ⟨α,K,hα,_,hf⟩ := he.1
  exact ⟨N,m,c,inferInstance,inferInstance,B,p,s.lift μ,hB,hp,h,h.topMixing ht,
    h.pressure (hf.continuous hα).measurable,h.equilibrium hp s he,s.push μ,
    s.independent μ,fun _ => s.support μ,fun _ _ => h.descend hp (s.push μ)⟩

end Flows.Anosov.Flow

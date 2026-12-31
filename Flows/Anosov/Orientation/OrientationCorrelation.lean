module

public import Flows.Anosov.Orientation.OrientationEquilibrium
public import Flows.Anosov.Orientation.OrientationOriented

/-! # The orientation cover and its lifted equilibrium measure -/

@[expose] public section
open Set MeasureTheory Flows.Framework
noncomputable section
namespace Flows.Anosov.Double.Lifts
variable {M N : Type} [MetricSpace M] [MetricSpace N]
    [MeasurableSpace M] [MeasurableSpace N] [BorelSpace M] [BorelSpace N]
    [ChartedSpace Space M] [ChartedSpace Space N]
    {A : Flow M} {B : Flow N} {p : Double M N}
    {μ : Measure M} {ν : Measure N} {φ : M → ℝ}
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Correlation identity.
Apply the projection formula to each integral and the intertwining identity to the time map. -/
theorem correlation_eq (h : p.Lifts A B) (hp : MeasurePreserving p.proj ν μ)
    {f g : M → 𝕜} (hf : Measurable f) (hg : Measurable g) (t : ℝ) :
    correlation B.borelFlow ν (f ∘ p.proj) (g ∘ p.proj) t =
      correlation A.borelFlow μ f g t := by
  have hi (u : M → 𝕜) (hu : Measurable u) :
      (∫ x, u (p.proj x) ∂ν) = ∫ x, u x ∂μ := by
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hu.aestronglyMeasurable]
  unfold correlation
  simp only [Function.comp_apply, Flow.borelFlow,h t,hi f hf,hi g hg]
  rw [hi (fun x => f x * g (A.act t x)) (hf.mul (hg.comp (A.spatial t).continuous.measurable))]

/-- Descent of a correlation bound.
Pull both observables back with the same exponents and constants. -/
theorem rate (h : p.Lifts A B) (hs : p.Short) (hp : MeasurePreserving p.proj ν μ)
    {α β C c : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hm : CorrelationRate B.borelFlow ν 𝕜 α β C c) :
    CorrelationRate A.borelFlow μ 𝕜 α β C c := by
  intro f g K L hf hg t ht
  rw [← h.correlation_eq hp (hf.continuous ha).measurable (hg.continuous hb).measurable]
  exact hm _ _ K L (hs.holder ha hf) (hs.holder hb hg) t ht

/-- Descent of exponential mixing.
Keep the decay constants for every pair of exponents. -/
theorem descend (h : p.Lifts A B) (hs : p.Short) (hp : MeasurePreserving p.proj ν μ)
    (hm : B.ExponentialMixing ν 𝕜) : A.ExponentialMixing μ 𝕜 := by
  intro α β ha ha' hb hb'
  obtain ⟨C,c,hC,hc,hbnd⟩ := hm α β ha ha' hb hb'
  exact ⟨C,c,hC,hc,h.rate hs hp ha hb hbnd⟩

end Flows.Anosov.Double.Lifts

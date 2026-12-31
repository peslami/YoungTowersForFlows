module

public import Flows.Anosov.AdaptedMetric.MetricVariational
public import Flows.Anosov.Sections.SectionEquilibriumReduction

/-! # Returning the correlation estimates to the given metric -/

@[expose] public section
open Set Filter Real MeasureTheory Flows.Framework
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Flow
open Scales Equilibrium
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    [BorelSpace M] {A : Flow M} {μ ν σ : Measure M} {φ : M → ℝ} {P : ℝ}

/-- The two scalar fields.
Retain the same rate for real and complex observables. -/
theorem rates_mixing (h : Rates A μ) :
    A.ExponentialMixing μ ℝ ∧ A.ExponentialMixing μ ℂ := by
  constructor
  · intro α β ha ha' hb hb'
    obtain ⟨C,c,hC,hc,hr,_⟩ := h α β ha ha' hb hb'
    exact ⟨C,c,hC,hc,hr⟩
  intro α β ha ha' hb hb'
  obtain ⟨C,c,hC,hc,_,hr⟩ := h α β ha ha' hb hb'
  exact ⟨4*C,c,by positivity,hc,hr⟩

/-- Oriented reduction for exponential mixing.
The input estimate concerns the same flow in the adapted metric.
Only the Hölder constants change on returning to the original distance. -/
theorem oriented_mixing (ho : A.Oriented) (ht : A.TopMixing) (he : A.Equilibrium φ μ)
    (h : ∀ G : A.AdaptedMetric, @Flow.Oriented M G.space _ G.model →
      @Flow.TopMixing M G.space _ G.model →
      @Flow.Equilibrium M G.space _ _ G.model φ μ →
      @Rates M G.space _ _ _ G.model μ) :
    A.ExponentialMixing μ ℝ ∧ A.ExponentialMixing μ ℂ := by
  obtain ⟨G⟩ := A.adapted_metric
  have hr := h G ho ht ((G.equilibrium_iff φ μ).mpr he)
  have hm := @rates_mixing M G.space _ _ _ G.model μ hr
  exact ⟨G.mixing hm.1,G.mixing hm.2⟩

namespace AdaptedMetric

/-- Transfer of simultaneous bounds.
The two powers of the distance comparison multiply the prefactor.
The factor four between the complex and real estimates is preserved. -/
theorem rates (G : A.AdaptedMetric) (h : @Rates M G.space _ _ _ G.model μ) :
    Rates A μ := by
  obtain ⟨D,hD,hb⟩ := G.comparable_dist
  have hd := zero_lt_one.trans_le hD
  intro α β hα hα' hβ hβ'
  obtain ⟨C,c,hC,hc,hr,hg⟩ := h α β hα hα' hβ hβ'
  refine ⟨C * D^α * D^β,c,by positivity,hc,?_,?_⟩
  · intro f g K L hf hg t ht
    have he := hr f g _ _ (change_bound _ G.space hD (fun x y => (hb x y).2) hα hf)
      (change_bound _ G.space hD (fun x y => (hb x y).2) hβ hg) t ht
    exact he.trans_eq (by ring)
  intro f g K L hf hg' t ht
  have he := hg f g _ _ (change_bound _ G.space hD (fun x y => (hb x y).2) hα hf)
    (change_bound _ G.space hD (fun x y => (hb x y).2) hβ hg') t ht
  exact he.trans_eq (by ring)

end AdaptedMetric
end Flows.Anosov.Flow

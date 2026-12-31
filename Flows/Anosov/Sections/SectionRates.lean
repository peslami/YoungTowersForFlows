module

public import Flows.Anosov.Sections.SectionCommonCenter

/-! # Correlation estimates in both directions of time -/

@[expose] public section
open scoped ENNReal
open Set Filter MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow Transverse Visits Passage Relative Metric Scales
open Manifold
open scoped NNReal Topology
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M}  {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}

namespace Scales



/-- Reversal of the two observables.
The correlation uses the product without conjugation. -/
theorem reverse_rate {𝕜 : Type*} [RCLike 𝕜] {b P : ℝ}
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (h : CorrelationRate A.borelFlow μ 𝕜 b a P d) :
    CorrelationRate A.backward.borelFlow μ 𝕜 a b P d := by
  intro f g K L hf hg t ht
  have he : correlation A.backward.borelFlow μ f g t = correlation A.borelFlow μ g f t := by
    let F := fun x => f x * g (A.act (-t) x)
    let E : M ≃ᵐ M := {
      toFun := A.act t
      invFun := A.act (-t)
      left_inv x := by rw [A.add,neg_add_cancel,A.zero]
      right_inv x := by rw [A.add,add_neg_cancel,A.zero]
      measurable_toFun := (hp t).measurable
      measurable_invFun := (hp (-t)).measurable }
    have hm : MeasurableEmbedding (A.act t) := E.measurableEmbedding
    have hF := (hp t).integral_comp hm F
    unfold correlation
    change (∫ x, F x ∂μ) - _ = (∫ x, g x * f (A.act t x) ∂μ) - _
    rw [← hF,mul_comm (∫ x, f x ∂μ)]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    unfold F
    rw [A.add,neg_add_cancel,A.zero,mul_comm]
  rw [he,mul_right_comm _ K L]
  exact h g f L K hg hf t ht

/-- Uniform real and complex rates. -/
def Rates (A : Flow M) (μ : Measure M) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ CorrelationRate A.borelFlow μ ℝ a b P d ∧
      CorrelationRate A.borelFlow μ ℂ a b (4*P) d

/-- The exponents exchange places. -/
theorem Rates.reverse (h : Rates A μ) (hp : ∀ t, MeasurePreserving (A.act t) μ μ) :
    Rates A.backward μ := by
  intro a b ha ha' hb hb'
  obtain ⟨P,d,hP,hd,hr,hc⟩ := h b a hb hb' ha ha'
  exact ⟨P,d,hP,hd,reverse_rate hp hr,reverse_rate hp hc⟩

/-- Use one disk for all exponents. -/
theorem SmallStars.rates (h : SmallStars A μ) : Rates A μ := by
  obtain ⟨_,hs⟩ := h
  obtain ⟨_,_,_,_,_,ht⟩ := hs 1 one_pos
  exact ht.rates

/-- Both time directions from the chosen direction. -/
theorem rates_both (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (h : SmallStars A μ ∨ SmallStars A.backward μ) : Rates A μ ∧ Rates A.backward μ := by
  rcases h with h|h
  · exact ⟨h.rates,h.rates.reverse hp⟩
  have hh := h.rates.reverse (fun t => hp (-t))
  rw [twice_backward] at hh
  exact ⟨hh,h.rates⟩

module

public import Flows.Anosov.Sections.SectionProjection

/-! # First-return Young structure with the original phase measure -/

@[expose] public section
open scoped ENNReal
open Set Filter MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow Transverse Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}

namespace Records.PlaqueDomain
variable (Q : PlaqueDomain U) {c ρ ζ K C : ℝ}

variable {Q} (H : Q.UniformReturns m c ρ ζ K C)
    {β : ℝ} (B : IntervalData m Q.origins.I Q.origins.J β)


namespace UniformReturns
include H

set_option maxHeartbeats 1000000 in
/-- Young structure from the visit estimates.
The decay of the return tail is measured in flow time. Every
realization has the given phase measure. -/
theorem realization [IsFiniteMeasure m]
    (hs : Q.Separated c) (ht : A.TwoSided U.b Q.origins.I Q.origins.J ε)
    (hi : Transverse.InBox μ U.b m) (hv : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hβ : 0 < β) (hn : (interior Q.origins.I).Nonempty)
    (hx : ∀ x z : Q.origins.I, dist x z ≤ 1)
    (hy : ∀ y v : Q.origins.J, dist y v ≤ 1)
    {χ : M → ℝ} (hχ : Visit χ)
    (Z : Set ℝ)
    (hu : ∀ p, 0 < χ p → ∃ w ∈ Q.origins.I ×ˢ Q.origins.J,
      w.1 ∈ Z ∧ ∃ s ∈ Ioo (0:ℝ) c, p = A.act s (Q.origins.oS w.1 w.2))
    (h₁ : Q.origins.a = 0) (h₂ : Q.origins.d = 0) (h₃ : Q.origins.h = 0)
    (ha : 0 < a)
    (hb : DeficitBounds U μ (firstMarginal m Q.origins.I Q.origins.J Q.origins.I)
      Q.origins.I (fun x => strong (outer_origin U) ((x,0),0)) χ a T) :
    letI : MeasurableSpace Q.Index := ⊤
    ∃ Y : YoungStructure A.borelFlow Q.origins.I Q.origins.J (Fin 1 → Q.Index),
      Y.ExponentialTail ∧ Y.B = (Q.data c).block Q.next 1 ∧
      Y.b = (fun p => Q.origins.oS p.1 p.2) ∧ Y.u = (fun p => Q.origins.oU p.1 p.2) ∧
      Y.F = Q.next ∧ Y.A = blockStrip Q.next Q.strip 1 ∧ Y.ν = B.ξ ∧ Y.ζ = min β ζ ∧
      0 < (∫ x, (Q.data c).timeS x ∂B.ξ) ∧
      ∀ V : Y.Realization, MeasurePreserving (fun p => (p.1,V.π p.2)) V.E.m B.ρ ∧
        V.phaseMeasure = μ := by
  let _ : MeasurableSpace Q.Index := ⊤
  obtain ⟨d,hd,hm⟩ := H.exponential_moment B hs hχ Z hu h₁ h₂ h₃ ha hb
  obtain ⟨Y,htail,hB,hs',hu',hf,hA,hν,hζ,hpos,hV⟩ := H.young B hi hv hβ hn hx hy hd hm
  refine ⟨Y,htail,hB,hs',hu',hf,hA,hν,hζ,hpos,fun V => ⟨(hV V).1,?_⟩⟩
  have : IsFiniteMeasure V.phaseMeasure := ⟨V.phase_invariant.1.trans_lt ENNReal.one_lt_top⟩
  ext E hE
  let g := E.indicator (1 : M → ℝ)
  have hg : Measurable g := measurable_one.indicator hE
  have hL : ∀ x, |g x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ E <;> simp [g,hx]
  have hh := ((hV V).2 g 1 hg hL).trans (H.segment B hs ht hi hv he hμ g 1 hg hL).symm
  unfold g at hh
  rw [integral_indicator_one hE,integral_indicator_one hE] at hh
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hh

end UniformReturns
end Records.PlaqueDomain
end Flows.Anosov

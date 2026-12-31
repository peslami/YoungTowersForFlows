module

public import Flows.Framework.Sections.SectionContraction

/-! # Transferring section boxes to every sufficiently large iterate -/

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
variable (H : Alignment (k.chart h).rectangle)
    [MetricSpace M] [MetricSpace Y] {C c α β J lam : ℝ}
open Boxes

/-- Transfer of the distance boxes. For every large
grouping the return has the original phase measure. The pointwise
conditions use all supported futures and the unit density. -/
theorem boxes (hy : ∀ᶠ n : ℕ in atTop, k.Grouped h H n)
    (hc : Contact.Contracts (k.branches h H) (distance D P ν) J lam)
    (hb : Contact.Scales H.shift (ν.comap Subtype.val) m (distance D P ν) C c α β) :
    ∀ᶠ n : ℕ in atTop, ∃ T : YoungStructure ψ ν.support Y (Fin n → D.Positive P.f ν),
      T.ExponentialTail ∧ T.B = (k.branches h H).block k.advance n ∧
      T.b = H.stable ∧ T.u = H.unstable ∧ T.F = k.advance^[n] ∧
      T.A = blockStrip k.advance k.piece n ∧ T.ν = ν.comap Subtype.val ∧
      ∀ V : T.Realization, V.phaseMeasure = P.phase μ ∧ V.stableMeasure = m ∧
        Conditions T.B T.F T.ν V.stableMeasure univ (Visits.fullFamily T.F T.mass)
          (2*C) c 1 (1/2) β α := by
  have hν : (ν.comap (Subtype.val : ν.support → X)) univ = 1 := by
    simpa using ((inclusion ν).measure_preimage MeasurableSet.univ.nullMeasurableSet).trans h.future
  let _ : IsFiniteMeasure m := ⟨h.past.trans_lt ENNReal.one_lt_top⟩
  filter_upwards [hy,hb.blocks k.advance hν H.measurable_origins.2.2 hc] with n hn hh
  obtain ⟨T,ht,hB,hb',hu,hF,hA,hν',hV⟩ := hn
  refine ⟨T,ht,hB,hb',hu,hF,hA,hν',fun V => ⟨(hV V).1,(hV V).2.1,?_⟩⟩
  rw [(hV V).2.1,hB]
  have hs := hh.2
  rw [← hF] at hs
  have he : ∀ σ : Measure ν.support, σ = ν.comap Subtype.val → ∀ hσ : σ univ = 1,
      Conditions ((k.branches h H).block k.advance n) T.F σ m univ
        (Visits.fullFamily T.F hσ) (2*C) c 1 (1/2) β α := by
    rintro _ rfl _
    exact hs
  exact he T.ν hν' T.mass

/-- Mixing from the section boxes. Choose a grouping
before fixing the two Hölder exponents. -/
theorem mixing (hy : ∀ᶠ n : ℕ in atTop, k.Grouped h H n)
    (hc : Contact.Contracts (k.branches h H) (distance D P ν) J lam)
    (hb : Contact.Scales H.shift (ν.comap Subtype.val) m (distance D P ν) C c α β) :
    ∀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
      ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ CorrelationRate ψ (P.phase μ) ℝ a b A d ∧
        CorrelationRate ψ (P.phase μ) ℂ a b (4*A) d := by
  obtain ⟨_,T,ht,_,_,_,_,_,_,hV⟩ := (k.boxes h H hy hc hb).exists
  obtain ⟨V⟩ := T.realize
  rw [← (hV V).1]
  exact (V.main _ (hV V).2.2 ht).2.1

end Kept
end Product
end SectionAgreement
end Flows.Framework

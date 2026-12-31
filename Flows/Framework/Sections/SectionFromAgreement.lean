module

public import Flows.Framework.Sections.SectionReturnTests

/-! # Flows with a section in the agreement coordinates -/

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
open Filter Topology SectionGrid
open scoped ENNReal
variable {M : Type*} [MeasurableSpace M] [MetricSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S} {μ : Measure S} {lam : ℝ}

open Boxes

variable [BorelSpace M] [StandardBorelSpace M] [TopologicalSpace.SeparableSpace M]
    {Z : Set M} {d : ℕ} {K B κ a C L : ℝ} {U : CoordinatesMap d (TowerData.surface P μ Z) K}

set_option maxHeartbeats 1800000 in
/-- Theorem 21.6 (Flows with a section).
The regular states embed as a Borel subset of the section. Use the
agreement metrics and their Borel structures, without assuming a topology
on either label space in advance. Every positive word describes a first
return to the original product. All sufficiently long groupings have
both box estimates with the same exponents. -/
theorem from_section (D : A.Product X Y)
    (he : MeasurableEmbedding P.embed) (hz : range P.embed ⊆ Z)
    (hl : 0 < lam) (hd : 0 < d) (hk : 1 ≤ K) (hb : 0 < B) (hv : U.Density B)
    (hκ : 0 < κ) (ha : 0 < a) (hc : 0 < C) (hL : 0 < L) :
    let _ := D.futureMetric hl
    let _ := D.pastMetric hl
    let _ := _root_.borel X
    let _ := _root_.borel Y
    ∀ q : D.ReturnTests P μ lam,
      U.SmallRectangles (P.embed ∘ D.point) q.displacementTime κ a C L →
    (∃ (F : q.ν.support → q.ν.support) (I : D.Positive P.f q.ν → Set q.ν.support)
        (E : D.Positive P.f q.ν → Y → Y) (D' l s b : ℝ),
      (∀ i, ∀ x ∈ I i, ∀ y, D.First P.f x.val y (i.val.1+1) ∧
        P.f^[i.val.1+1] (D.point (x.val,y)) = D.point ((F x).val,E i y)) ∧
      ∀ᶠ n : ℕ in atTop, ∃ T : YoungStructure ψ q.ν.support Y (Fin n → D.Positive P.f q.ν),
        T.ExponentialTail ∧ T.F = F^[n] ∧ T.A = blockStrip F I n ∧ T.ν = q.ν.comap Subtype.val ∧
        ∀ V : T.Realization, V.phaseMeasure = P.phase μ ∧ V.stableMeasure = q.m ∧
          Conditions T.B T.F T.ν V.stableMeasure univ (Visits.fullFamily T.F T.mass)
            D' l 1 (1/2) b s) ∧
    (∀ p q : ℝ, 0 < p → p ≤ 1 → 0 < q → q ≤ 1 →
      ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ CorrelationRate ψ (P.phase μ) ℝ p q A d ∧
        CorrelationRate ψ (P.phase μ) ℂ p q (4*A) d) := by
  intro mX mY bX bY q hg
  let _ := standard_of_embedding he
  obtain ⟨hx,hy,hp⟩ := D.coordinates hl
  let _ := hx.1
  let _ := hy.1
  let _ := hx.standard
  let _ := hy.standard
  let _ := hx.2.1
  obtain ⟨B₀,h₀⟩ := hg.diameter hk (fun _ hx => hz (range_comp_subset_range _ _ hx))
  let t := q.data hp (D.rates q.inverse.injective q.shift hl) h₀
  obtain ⟨w⟩ := t.joint.equiv.nonempty
  obtain ⟨⟨D',l,s,b,h⟩,hm⟩ := t.section_mixing w D.base.2 Z he hx hy hz hd hk hb hv hκ ha hc hL hg
  refine ⟨⟨t.words.advance,t.words.piece,fun i => (t.words.word i).past,D',l,s,b,?_,?_⟩,hm⟩
  · rintro i _ ⟨x,rfl⟩ y
    rw [(t.words.recover i x).1]
    exact ⟨(t.words.word i).first x y,(t.words.word i).hit x y⟩
  filter_upwards [h] with n hn
  obtain ⟨T,ht,_,_,_,hf,hA,hν,hV⟩ := hn
  exact ⟨T,ht,hf,hA,hν,hV⟩

end Product
end SectionAgreement
end Flows.Framework

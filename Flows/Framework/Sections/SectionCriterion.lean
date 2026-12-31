module

public import Flows.Framework.Sections.SectionPhysicalMass

/-! # Flows with a section -/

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
variable {M : Type*} [MeasurableSpace M] [MetricSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S} {g : S → S} {lam C K L ζ : ℝ}
variable [MetricSpace X] [MetricSpace Y]
namespace TowerData
variable (t : D.TowerData P μ ν m)
variable [BorelSpace X] [BorelSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    [SecondCountableTopology X]
variable (w : ν.support) (v : Y)
open SectionGrid
variable (Z : Set M) (he : MeasurableEmbedding P.embed)

variable [BorelSpace M]
    {d : ℕ} {κ a B : ℝ} {U : CoordinatesMap d (surface P μ Z) K}

include he in
/-- Contact scales of the actual return.
Use only the affine and temporal assertions in the local cube test.
The density comparison comes from the original product formula. -/
theorem physical_scales (hz : range P.embed ⊆ Z) (hd : 0 < d)
    (hk : 1 ≤ K) (hb : 0 < B) (hv : U.Density B)
    (hκ : 0 < κ) (ha : 0 < a) (hc : 0 < C) (hl : 0 < L)
    (h : U.SmallRectangles (P.embed ∘ D.point) t.temporal κ a C L) :
    ∃ D' l s b : ℝ, Contact.Scales (t.origins w v).shift (ν.comap Subtype.val) m
      (Kept.distance D P ν) D' l s b := by
  have hmass : area (surface P μ Z) univ = 1 := by
    change μ.map P.embed univ = _
    rw [he.map_apply,preimage_univ,t.mass]
  let _ : IsFiniteMeasure (area (surface P μ Z)) := ⟨hmass.trans_lt ENNReal.one_lt_top⟩
  have hr : ∀ᵐ p ∂area (surface P μ Z), p ∈ admissible (surface P μ Z) :=
    (t.retained_ae w v Z he).mono fun _ hp => hp.1
  obtain ⟨H,hq⟩ := t.region_density w v Z he
  let i := t.physicalInclusion w v Z he
  have ht := i.local_geometry hz h hk hd hc hl hκ hq
  have hk' := zero_lt_one.trans_le hk
  rw [← t.region_distance w v Z he]
  exact ht.scales hmass hr hz hd hk hb hv hq t.joint.lower (by positivity) ha
    (by positivity) ((h.margin hd).mono fun _ hm x hx => hm x (i.original hx))

open Boxes
variable [TopologicalSpace.SeparableSpace M]
include he in
/-- Section criterion after the choice of coordinates.
All sufficiently long groupings of the first return admit the same
contact exponents. Every realization gives the original flow measure.
For each pair of Hölder exponents the constants in the correlation
estimate work for all real and complex observables. -/
theorem section_mixing (hx : BorelCoordinate X) (hy : BorelCoordinate Y)
    (hz : range P.embed ⊆ Z) (hd : 0 < d) (hk : 1 ≤ K) (hb : 0 < B) (hv : U.Density B)
    (hκ : 0 < κ) (ha : 0 < a) (hc : 0 < C) (hl : 0 < L)
    (h : U.SmallRectangles (P.embed ∘ D.point) t.temporal κ a C L) :
    (∃ D' l s b : ℝ, ∀ᶠ n : ℕ in atTop, ∃ T : YoungStructure ψ ν.support Y (Fin n → D.Positive P.f ν),
      T.ExponentialTail ∧ T.B = (t.words.branches t.joint.equiv (t.origins w v)).block
        t.words.advance n ∧ T.b = (t.origins w v).stable ∧ T.u = (t.origins w v).unstable ∧
      T.F = t.words.advance^[n] ∧ T.A = blockStrip t.words.advance t.words.piece n ∧
      T.ν = ν.comap Subtype.val ∧
      ∀ V : T.Realization, V.phaseMeasure = P.phase μ ∧ V.stableMeasure = m ∧
        Conditions T.B T.F T.ν V.stableMeasure univ (Visits.fullFamily T.F T.mass)
          D' l 1 (1/2) b s) ∧
    (∀ p q : ℝ, 0 < p → p ≤ 1 → 0 < q → q ≤ 1 →
      ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ CorrelationRate ψ (P.phase μ) ℝ p q A d ∧
        CorrelationRate ψ (P.phase μ) ℂ p q (4*A) d) := by
  obtain ⟨D',l,s,b,ht⟩ := t.physical_scales w v Z he hz hd hk hb hv hκ ha hc hl h
  exact ⟨⟨2*D',l,s,b,t.boxes w v hx hy ht⟩,t.mixing w v hx hy ht⟩

end TowerData
end Product
end SectionAgreement
end Flows.Framework

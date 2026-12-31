module

public import Flows.Framework.Sections.SectionPrepared

/-! # The Young structures obtained from a general section -/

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
variable [BorelSpace M] [TopologicalSpace.SeparableSpace M]

set_option maxHeartbeats 800000 in
/-- The section tower. Every sufficiently long
iterate gives a Young structure with exponential tail and the original
phase measure in every realization. The construction at this stage
requires no geometric boxes. -/
theorem tower (hx : BorelCoordinate X) (hy : BorelCoordinate Y) :
    ∀ᶠ n : ℕ in atTop, t.words.Grouped t.joint.equiv (t.origins w v) n := by
  let _ : IsFiniteMeasure μ := ⟨t.mass.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨G,hd,hG,hr⟩ := t.rectangle w v
  have hL := zero_lt_one.trans_le t.joint.lower
  have hC := zero_lt_one.trans_le t.constant
  have hl := t.rates.positive
  have h₈ : (t.origins w v).Late t.c t.C := fun x => t.late x.val
  refine t.words.young t.joint.equiv (t.origins w v) hx hy t.invariant
    t.joint.positive t.phase t.roof t.lower t.upper t.visits t.frequency t.rate hC.le
    h₈ t.decay hC (t.tests_supported w v hx) (lt_min t.exponent one_pos) (min_le_right _ _)
    (J := t.C+t.C*t.C) ?_ (exp_pos (-t.lam)) (exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
    ?_ ?_ hd hL hG (mul_nonneg hC.le hL.le) ?_
  · intro x z y
    exact (t.shift_bound w v x z y).trans (mul_le_mul_of_nonneg_left
      (t.power dist_nonneg (hx.2.2.2 x.val z.val)).1 (by positivity))
  · exact fun i x z => t.rates.inverse i.val (t.words.word i) x.val z.val
  · exact fun i => t.rates.past i.val (t.words.word i)
  exact fun x z y => (hr x z y).trans (mul_le_mul_of_nonneg_left
    (t.power dist_nonneg (hx.2.2.2 x.val z.val)).1 (mul_nonneg hC.le hL.le))

open Boxes
variable {c α β : ℝ}

/-- Young structures with distance boxes. For
each sufficiently long grouping the same boxes work in every realization. -/
theorem boxes (hx : BorelCoordinate X) (hy : BorelCoordinate Y)
    (hb : Contact.Scales (t.origins w v).shift (ν.comap Subtype.val) m
      (Kept.distance D P ν) C c α β) :
    ∀ᶠ n : ℕ in atTop, ∃ T : YoungStructure ψ ν.support Y (Fin n → D.Positive P.f ν),
      T.ExponentialTail ∧ T.B = (t.words.branches t.joint.equiv (t.origins w v)).block
        t.words.advance n ∧ T.b = (t.origins w v).stable ∧ T.u = (t.origins w v).unstable ∧
      T.F = t.words.advance^[n] ∧ T.A = blockStrip t.words.advance t.words.piece n ∧
      T.ν = ν.comap Subtype.val ∧
      ∀ V : T.Realization, V.phaseMeasure = P.phase μ ∧ V.stableMeasure = m ∧
        Conditions T.B T.F T.ν V.stableMeasure univ (Visits.fullFamily T.F T.mass)
          (2*C) c 1 (1/2) β α :=
  t.words.boxes t.joint.equiv (t.origins w v) (t.tower w v hx hy) (t.contracts w v) hb

/-- Mixing criterion in terms of distance boxes.
The rate is uniform over observables at each pair of exponents. -/
theorem mixing (hx : BorelCoordinate X) (hy : BorelCoordinate Y)
    (hb : Contact.Scales (t.origins w v).shift (ν.comap Subtype.val) m
      (Kept.distance D P ν) C c α β) :
    ∀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
      ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ CorrelationRate ψ (P.phase μ) ℝ a b A d ∧
        CorrelationRate ψ (P.phase μ) ℂ a b (4*A) d :=
  t.words.mixing t.joint.equiv (t.origins w v) (t.tower w v hx hy) (t.contracts w v) hb

end TowerData
end Product
end SectionAgreement
end Flows.Framework

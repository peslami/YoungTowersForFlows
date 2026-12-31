module

public import Flows.Framework.Sections.SectionShiftBounds

/-! # Preparing the supported rectangle under the section hypotheses -/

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

/-- Law with a regular representative. Both
normalizations of the density are obtained from (Q1). Only its
four-point bound in (Q6) is needed for regularity. -/
theorem rectangle :
    ∃ G : ν.support × Y → ℝ,
      RectangleLaw (t.words.branches t.joint.equiv (t.origins w v))
        t.words.advance t.words.piece (t.words.chart t.joint.equiv).rectangle.R
        (ν.comap Subtype.val) m ((t.words.chart t.joint.equiv).normalized μ) G ∧
      (∀ p, G p ∈ Icc t.L⁻¹ t.L) ∧
      ∀ x z y, |G (x,y)-G (z,y)| ≤ t.C*t.L*dist x z := by
  let _ : IsFiniteMeasure μ := ⟨t.mass.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure ν := ⟨t.joint.future.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure m := ⟨t.joint.past.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨G,hG,hg,hb,hd⟩ := supported_density t.joint.future t.joint.lower
    (zero_le_one.trans t.constant) t.joint.measurable t.joint.bound t.joint.stable
    t.joint.unstable (t.ratio.mono fun y hy => hy.mono fun p hp => hp.mono fun a ha =>
      t.rates.ratio (u := fun x z => |t.J x y * t.J z a / (t.J x a * t.J z y) - 1|) ha)
  obtain ⟨hν,hm⟩ := t.joint.marginals
  exact ⟨G,t.words.law t.joint.equiv (t.origins w v) t.flights.inverse.injective
    t.invariant (t.visits.hit t.frequency t.rate) t.joint.positive t.joint.density hν hm
    t.joint.measurable rfl hG (fun p =>
      (inv_pos.mpr (zero_lt_one.trans_le t.joint.lower)).trans_le (hb p).1) hg,hb,hd⟩

/-- Backward and shift estimates. A common exponent
applies to both estimates, including when the given exponent exceeds one. -/
theorem tests_supported (hx : BorelCoordinate X) :
    ψ.UnstableTests (t.origins w v).unstable (min t.ζ 1) t.C := by
  have hu := t.words.unstable_tests t.joint.equiv t.flights t.tests w v
  constructor
  · intro g hg x z y s hs
    exact (hu.unstable g hg x z y s hs).trans
      (mul_le_mul_of_nonneg_left (t.power dist_nonneg (hx.2.2.2 x.val z.val)).2
        (zero_le_one.trans t.constant))
  intro g hg x y s a ha
  exact (hu.shift g hg x y s a ha).trans
    (mul_le_mul_of_nonneg_left (t.power (abs_nonneg _) ha).2 (zero_le_one.trans t.constant))

/-- Physical contraction under the section hypotheses.
Use the original metric on section states. -/
theorem contracts :
    Contact.Contracts (t.words.branches t.joint.equiv (t.origins w v))
      (Kept.distance D P ν) t.C (exp (-t.lam)) :=
  t.words.physical t.joint.equiv (t.origins w v) t.flights.inverse t.rates.positive
    (zero_le_one.trans t.constant) t.contraction

end TowerData
end Product
end SectionAgreement
end Flows.Framework

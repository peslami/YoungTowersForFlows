import Flows.Billiards3D.Towers.JoinPredecessor

/-! # Both return maps on the restricted product -/

open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal Classical
noncomputable section
namespace Flows.Billiards3D.Section.Block

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} (A : Block S) {H : A.I × A.J → ℝ} {L l : ℝ} {k : ℕ}
    (R : Steps S) [MetricSpace A.I] [BorelSpace A.I]

/-- Two maps of the restricted product.
Outside the chosen set of pasts the first component of the inverse is constant. -/
def advance (u : A.first.support) (p : A.first.support × A.J) :=
  let q := A.revisit R.next (A.includePair p)
  (Support.cut A.first u q.1,q.2)

/-- Retreat. -/
def retreat (u : A.first.support) (D : Set A.J) (p : A.first.support × A.J) :=
  let q := A.revisit R.prev (A.includePair p)
  (if p.2 ∈ D then Support.cut A.first u q.1 else u,q.2)

/-- Advance meas. -/
theorem advance_meas (u : A.first.support) : Measurable (A.advance R u) := by
  have h := (A.revisit_meas R.next_mass.measurable).comp A.include_meas.measurable
  exact ((Support.cut_meas A.first u).comp h.fst).prodMk h.snd

/-- Retreat meas. -/
theorem retreat_meas (u : A.first.support) {D : Set A.J} (hd : MeasurableSet D) :
    Measurable (A.retreat R u D) := by
  have h := (A.revisit_meas R.prev_mass.measurable).comp A.include_meas.measurable
  exact (Measurable.ite (measurable_snd hd) ((Support.cut_meas A.first u).comp h.fst)
    measurable_const).prodMk h.snd

omit [BorelSpace A.I] in
/-- Advance first. -/
theorem advance_first (u : A.first.support) (h₃ : A.Spaced k)
    (x : A.first.support) (y v : A.J) :
    (A.advance R u (x,y)).1 = (A.advance R u (x,v)).1 :=
  congrArg (Support.cut A.first u) (A.common_future R h₃ x y v).2

omit [BorelSpace A.I] in
/-- Retreat second. -/
theorem retreat_second (u : A.first.support) (D : Set A.J) (h₃ : A.Spaced k)
    (x : A.first.support) (y : A.J) :
    (A.retreat R u D (x,y)).2 = (A.retreat R u D (u,y)).2 :=
  (A.common_past R h₃ y x u).2

omit [BorelSpace A.I] in
/-- The inverse on a retained past. -/
theorem retreat_val (u : A.first.support) (D : Set A.J) (p : A.first.support × A.J)
    (hy : p.2 ∈ D) (hx : (A.revisit R.prev (A.includePair p)).1 ∈ A.first.support) :
    A.includePair (A.retreat R u D p) = A.revisit R.prev (A.includePair p) := by
  simp only [retreat,ite_eq_left hy]
  exact Prod.ext (ite_eq_left hx) rfl

variable [SecondCountableTopology A.I]

/-- The original coordinates of both restricted returns. -/
theorem maps_ae (hT : T.FiniteHorizon) (h₁ : A.Q1 H L) (u : A.first.support)
    (D : Set A.J) (hd : ∀ᵐ y ∂A.second, y ∈ D) :
    (A.includePair ∘ A.advance R u =ᵐ[A.retained H] A.revisit R.next ∘ A.includePair) ∧
    (A.includePair ∘ A.retreat R u D =ᵐ[A.retained H] A.revisit R.prev ∘ A.includePair) := by
  have hp := (A.include_mass h₁).quasiMeasurePreserving
  have hn := (A.revisit_preserves hT R.next_mass).quasiMeasurePreserving.ae A.retained_ae
  have hr := (A.revisit_preserves hT R.prev_mass).quasiMeasurePreserving.ae A.retained_ae
  have hy : ∀ᵐ p ∂A.mass, p.2 ∈ D := ae_of_ae_map measurable_snd.aemeasurable hd
  constructor
  · filter_upwards [hp.ae hn] with p hx
    exact Prod.ext (ite_eq_left hx) rfl
  filter_upwards [hp.ae hr,hp.ae hy] with p hx hy
  exact A.retreat_val R u D p hy hx

end Flows.Billiards3D.Section.Block

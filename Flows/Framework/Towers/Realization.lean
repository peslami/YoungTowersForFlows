module

public import Flows.Framework.Towers.YoungExtension

/-! # Realization of a Young structure

The symbolic extension, stable projection and suspension use the same
base measure. The suspension acts on the ambient product with the
measure carried by the half-open tower.
-/

@[expose] public section
open MeasureTheory Set Function Filter Topology
namespace Flows.Framework.YoungStructure
open Tower Past NaturalExtension
variable {ι X Y M : Type*} [MeasurableSpace ι] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MetricSpace M] [MeasurableSpace M]
    {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)

/-- Realization of a Young structure. The symbolic
past lies in a shift-invariant set of full measure. The return and roof
versions used by the suspension agree with the originals almost
everywhere. -/
structure Realization where
  E : NaturalExtension T.B T.q T.F T.A T.ν T.ζ
  π : (ℕ → ι) → Y
  measurable : Measurable π
  good : Set (ℕ → ι)
  borel : MeasurableSet good
  full : ∀ᵐ a ∂E.m.snd, a ∈ good
  invariant : MapsTo tail good good
  limit : ∀ a ∈ good, ∀ v, Tendsto (fun n => T.B.prefix (pastWord a n) v) atTop (𝓝 (π a))
  code : ∀ a ∈ good, π a = T.B.stable (a 0) (π (tail a))
  prepend_eq : ∀ᵐ p ∂E.m, π (prepend (E.label p.1) p.2) = T.B.stable (E.label p.1) (π p.2)
  D : Suspension (X × (ℕ → ι))
  forward_eq : D.R =ᵐ[E.m] forward T.F E.label
  backward_eq : D.R.symm =ᵐ[E.m] backward T.B
  roof_eq : D.r =ᵐ[E.m] (fun p => T.B.timeS p.1)
  lower_eq : D.c = T.c
  preserves : MeasurePreserving D.R E.m E.m
  intertwines : ∀ᵐ x ∂lift E.m (fun p => T.B.timeS p.1), ∀ t,
    uncurry (orbit ψ T.b π) (D.flow.act t x) = ψ.act t (uncurry (orbit ψ T.b π) x)

/-- Lower bound almost everywhere. The stable return
bound applies on the union of the strips. -/
theorem lower_ae : ∀ᵐ x ∂T.ν, T.c ≤ T.B.timeS x :=
  T.strips.cover.mono T.lower

/-- Existence of the tower. Construct the symbolic
measure before taking the stable limit. Use the stable return identity
to obtain the projection at all times. -/
theorem realize : Nonempty T.Realization := by
  let _ := T.countable
  let _ := T.symbols
  let _ : BorelSpace Y := T.past.1
  obtain ⟨E⟩ := T.extension
  obtain ⟨π,A,hπ,hA,ha,ht,hl,hc,he⟩ := E.projection T.stable_contraction (T.coding E)
  obtain ⟨D,hf,hg,hr,hd,hm,_,_,_,hi⟩ :=
    E.suspension T.timeS T.positive T.lower_ae T.stable_origin hπ he T.returnS
  exact ⟨⟨E,π,hπ,A,hA,ha,ht,hl,hc,he,D,hf,hg,hr,hd,hm,hi⟩⟩

namespace Realization
variable {T} (V : T.Realization)

/-- Stable marginal. Project the symbolic marginal
to the geometric stable coordinate. -/
noncomputable def stableMeasure : Measure Y := V.E.m.snd.map V.π

/-- Suspension measure. Use the original return
time in the definition of the half-open region. -/
noncomputable def towerMeasure : Measure ((X × (ℕ → ι)) × ℝ) :=
  lift V.E.m (fun p => T.B.timeS p.1)

/-- Phase measure. Each point of the suspension
is projected from its stable origin. -/
noncomputable def phaseMeasure : Measure M := V.E.phase ψ T.b V.π

/-- Stable mass. The coding is measurable and the
symbolic marginal has mass one. -/
theorem stable_mass : V.stableMeasure univ = 1 := by
  rw [stableMeasure, Measure.map_apply V.measurable MeasurableSet.univ, preimage_univ, V.E.mass]

/-- Tower mass. The roof has a finite positive mean
by the strip lower bound and integrability. -/
theorem tower_mass : V.towerMeasure univ = 1 := by
  obtain ⟨h0,hf,_⟩ := V.E.mean T.timeS T.integrable T.positive T.lower_ae
  exact lift_mass V.E.m (T.timeS.comp measurable_fst) h0 hf

/-- Invariant tower. The change of roof version affects
neither the mass nor the invariance identity. -/
theorem tower_preserves (t : ℝ) :
    MeasurePreserving (V.D.flow.act t) V.towerMeasure V.towerMeasure := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have h := V.D.preserves V.preserves t
  rw [lift_congr V.roof_eq] at h
  exact h

/-- Projected mass and invariance. The given flow
preserves the projected measure for every real time. -/
theorem phase_invariant : V.phaseMeasure univ = 1 ∧
    ∀ t, MeasurePreserving (ψ.act t) V.phaseMeasure V.phaseMeasure :=
  V.E.phase_invariant T.timeS T.integrable T.positive T.lower_ae T.stable_origin
    V.measurable V.prepend_eq T.returnS

/-- Count in the realized tower. The number of
completed returns from the section depends only on the future. -/
theorem return_count : ∀ᵐ p ∂V.E.m, ∀ t : ℝ, 0 ≤ t →
    V.D.count p t = T.partialMap.count p.1 t :=
  T.count_eq V.E V.preserves V.forward_eq V.roof_eq

end Realization
end Flows.Framework.YoungStructure

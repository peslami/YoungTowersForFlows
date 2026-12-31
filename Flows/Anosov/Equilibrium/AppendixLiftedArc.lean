module

public import Flows.Anosov.Equilibrium.AppendixShiftedLines

/-! # Measures on parametrized arcs -/

@[expose] public section
open Set Real MeasureTheory Function Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow
open Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a r R L α K P δ τ : ℝ} {φ : M → ℝ} {c B : ℝ≥0∞} {ha : 0 < a}
    {I : Set ℝ} {f g : ℝ → M} {s : ℝ → ℝ}

/-- Arclength lift of a parametrized arc.
Keep the original labels when changing the arclength coordinate. -/
structure LiftedArc (A : Flow M) (a : ℝ) (I : Set ℝ) (f : ℝ → M) where
  D : LeafDistance A ℝ a
  p : ℝ → ℝ
  line : D.UnitLine
  cont : ContinuousOn p I
  inj : InjOn p I
  eq : ∀ x ∈ I, D.point (p x) = f x

namespace LiftedArc

/-- Arc measure in the given labels. -/
def mass (U : A.LiftedArc a I f) (ha : 0 < a) (φ : M → ℝ) (P r : ℝ) : Measure ℝ :=
  projected U.p I (U.D.leafMeasure ha φ P r)

/-- Concentration on the label interval. -/
theorem supported (U : A.LiftedArc a I f) (hi : MeasurableSet I)
    (ha : 0 < a) (φ : M → ℝ) (P r : ℝ) : ∀ᵐ x ∂U.mass ha φ P r, x ∈ I := by
  rw [mass,projected,(MeasurableEmbedding.subtype_coe hi).ae_map_iff]
  exact ae_of_all _ (fun x => x.property)

/-- Transport of the arc measure.
The two continuous lifts need only be injective on the given interval. -/
theorem transport (U : A.LiftedArc a I f) (V : A.LiftedArc a I g)
    (h : MassBounds {D : LeafDistance A ℝ a | D.UnitLine} ha φ P r δ τ c B)
    (hφ : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-a*t))
    (hτ : 0 < τ) (hw : OrdConnected I) (hi : IsCompact I)
    (hs : ContinuousOn s I) (hl : ∀ x ∈ I, s x ≤ L) (hR : 0 ≤ R)
    (ht : ∀ x ∈ I, A.Tracks (f x) (g x) (s x) a R) :
    V.mass ha φ P r = (U.mass ha φ P r).withDensity
      (fun x => ENNReal.ofReal (exp (A.omegaPlus φ P (f x) (g x) (s x)))) := by
  have hm := hi.measurableSet
  have hv := Measure.restrict_eq_self_of_ae_mem (V.supported hm ha φ P r)
  have hu' := Measure.restrict_eq_self_of_ae_mem (U.supported hm ha φ P r)
  ext Z hz
  rw [withDensity_apply _ hz,← hv,← hu',Measure.restrict_apply hz,
    Measure.restrict_restrict hz]
  have he := h.label_transport hφ hα hr hu hτ U.line V.line hw hi
    U.cont U.inj V.cont V.inj hs hl hR
    (fun x hx => by rw [U.eq x hx,V.eq x hx]; exact ht x hx)
    (hz.inter hm) inter_subset_right
  refine he.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem (hz.inter hm)] with x hx
  rw [U.eq x hx.2,V.eq x hx.2]

end LiftedArc
end Flows.Anosov.Flow

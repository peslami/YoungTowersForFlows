module

public import Flows.Anosov.Equilibrium.AppendixLiftedArc

/-! # Integration over a lifted arc -/

@[expose] public section
open Set Real MeasureTheory Function Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow
open Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a r R L α K P δ τ : ℝ} {φ : M → ℝ} {c B : ℝ≥0∞} {ha : 0 < a}
    {I : Set ℝ} {f g : ℝ → M} {s : ℝ → ℝ}

namespace LiftedArc

/-- Continuity of the arc.
Read the arc in the complete line. -/
theorem continuous (U : A.LiftedArc a I f) : ContinuousOn f I :=
  (U.D.continuous.comp_continuousOn U.cont).congr (fun x hx => (U.eq x hx).symm)

/-- Integration with the transport density.
Only the density needs measurability, so the integrand may depend on a further plaque. -/
theorem integral (U : A.LiftedArc a I f) (V : A.LiftedArc a I g)
    (h : MassBounds {D : LeafDistance A ℝ a | D.UnitLine} ha φ P r δ τ c B)
    (hφ : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-a*t))
    (hτ : 0 < τ) (hw : OrdConnected I) (hi : IsCompact I)
    (hs : ContinuousOn s I) (hl : ∀ x ∈ I, s x ≤ L) (hR : 0 ≤ R)
    (ht : ∀ x ∈ I, A.Tracks (f x) (g x) (s x) a R)
    (w : ℝ → ℝ≥0∞) :
    (∫⁻ x, w x ∂V.mass ha φ P r) =
      ∫⁻ x, ENNReal.ofReal (exp (A.omegaPlus φ P (f x) (g x) (s x))) * w x
        ∂U.mass ha φ P r := by
  have hc : ContinuousOn (fun x => A.omegaPlus φ P (f x) (g x) (s x)) I := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact A.omega_continuous hφ hα ha hR
      (continuousOn_iff_continuous_domRestrict.mp U.continuous)
      (continuousOn_iff_continuous_domRestrict.mp V.continuous)
      (continuousOn_iff_continuous_domRestrict.mp hs) (fun x => ht _ x.property) P
  have hm := (ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hc)).aemeasurable
    (μ := U.mass ha φ P r) hi.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem (U.supported hi.measurableSet ha φ P r)] at hm
  rw [U.transport V h hφ hα hr hu hτ hw hi hs hl hR ht]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hm
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) w

end LiftedArc
end Flows.Anosov.Flow

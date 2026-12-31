module

public import Flows.Anosov.Equilibrium.AppendixOverlapTracking

/-! # Restriction and reparametrization of a lifted arc -/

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

variable {J : Set ℝ} {e : ℝ → ℝ}

/-- Changing the label on an arc.
Use the same complete line and compose the arclength coordinates. -/
def reparam (U : A.LiftedArc a J f) (hc : ContinuousOn e I)
    (hj : InjOn e I) (hm : MapsTo e I J) : A.LiftedArc a I (f ∘ e) :=
  ⟨U.D,U.p ∘ e,U.line,U.cont.comp hc hm,U.inj.comp hj hm,fun x hx => U.eq (e x) (hm hx)⟩

/-- Integration after reparametrization.
Read both integrals on the same complete line, restricting only the original labels. -/
theorem reparam_integral (U : A.LiftedArc a J f) (hc : ContinuousOn e I)
    (hj : InjOn e I) (hm : MapsTo e I J) (hi : IsCompact I) (hk : IsCompact J)
    (ha : 0 < a) (φ : M → ℝ) (P r : ℝ) (w : ℝ → ℝ≥0∞) :
    (∫⁻ x in e '' I, w x ∂U.mass ha φ P r) =
      ∫⁻ x, w (e x) ∂(U.reparam hc hj hm).mass ha φ P r := by
  let m := U.D.leafMeasure ha φ P r
  let v := w ∘ invFunOn U.p J
  have h₁ := projected_integral hk.measurableSet U.cont U.inj m hm.image_subset v
  have h₂ := projected_integral hi.measurableSet (U.cont.comp hc hm)
    (U.inj.comp hj hm) m (Subset.rfl : I ⊆ I) v
  rw [image_comp,h₁] at h₂
  have hs := (hi.image_of_continuousOn hc).measurableSet
  refine Eq.trans ?_ (h₂.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hs] with x hx
    simp only [v,comp_apply,U.inj.leftInvOn_invFunOn (hm.image_subset hx)]
  have he := (U.reparam hc hj hm).supported hi.measurableSet ha φ P r
  change ∀ᵐ x ∂projected (U.p ∘ e) I m, x ∈ I at he
  rw [Measure.restrict_eq_self_of_ae_mem he]
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  simp only [v,comp_apply,U.inj.leftInvOn_invFunOn (hm hx)]

/-- Comparison on a common label interval.
Change the labels and transport the measure on that interval alone. -/
theorem image_integral {J' : Set ℝ} (U : A.LiftedArc a J f) (V : A.LiftedArc a J' g)
    (h : MassBounds {D : LeafDistance A ℝ a | D.UnitLine} ha φ P r δ τ c B)
    (hφ : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-a*t))
    (hτ : 0 < τ) (hw : OrdConnected I) (hi : IsCompact I) (hk : IsCompact J)
    (hk' : IsCompact J') (hI : I ⊆ J) (hc : ContinuousOn e I)
    (hj : InjOn e I) (hm : MapsTo e I J')
    (hs : ContinuousOn s I) (hl : ∀ x ∈ I, s x ≤ L) (hR : 0 ≤ R)
    (ht : ∀ x ∈ I, A.Tracks (f x) (g (e x)) (s x) a R) (w : ℝ → ℝ≥0∞) :
    (∫⁻ x in e '' I, w x ∂V.mass ha φ P r) =
      ∫⁻ x in I, ENNReal.ofReal (exp (A.omegaPlus φ P (f x) (g (e x)) (s x))) * w (e x)
        ∂U.mass ha φ P r := by
  have h₀ : MapsTo id I J := hI
  rw [V.reparam_integral hc hj hm hi hk' ha φ P r]
  refine ((U.reparam continuousOn_id (injOn_id I) h₀).integral (V.reparam hc hj hm)
    h hφ hα hr hu hτ hw hi hs hl hR ht _).trans ?_
  have he := U.reparam_integral continuousOn_id (injOn_id I) h₀ hi hk ha φ P r
    (fun x => ENNReal.ofReal (exp (A.omegaPlus φ P (f x) (g (e x)) (s x))) * w (e x))
  rw [image_id] at he
  exact he.symm

end LiftedArc
end Flows.Anosov.Flow

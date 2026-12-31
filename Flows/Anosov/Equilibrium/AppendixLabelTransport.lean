module

public import Flows.Anosov.Equilibrium.AppendixCompactLabels

/-! # Weak stable transport with the unstable label fixed -/

@[expose] public section
open Set Real MeasureTheory Function Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a r R L α K P δ τ : ℝ} {φ : M → ℝ} {c B : ℝ≥0∞} {ha : 0 < a}
    {D E : LeafDistance A ℝ a} {p q s : ℝ → ℝ} {I Z : Set ℝ}

/-- Transport at fixed label.
Pass from each of two arclength parametrizations to a common compact interval. -/
theorem MassBounds.label_transport
    (h : MassBounds {D : LeafDistance A ℝ a | D.UnitLine} ha φ P r δ τ c B)
    (hφ : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-a*t))
    (hτ : 0 < τ) (hD : D.UnitLine) (hE : E.UnitLine)
    (hw : OrdConnected I) (hi : IsCompact I)
    (hp : ContinuousOn p I) (hp' : InjOn p I) (hq : ContinuousOn q I) (hq' : InjOn q I)
    (hs : ContinuousOn s I) (hl : ∀ x ∈ I, s x ≤ L) (hR : 0 ≤ R)
    (ht : ∀ x ∈ I, A.Tracks (D.point (p x)) (E.point (q x)) (s x) a R)
    (hz : MeasurableSet Z) (he : Z ⊆ I) :
    projected q I (E.leafMeasure ha φ P r) Z =
      ∫⁻ x in Z, ENNReal.ofReal (exp (A.omegaPlus φ P (D.point (p x)) (E.point (q x)) (s x)))
        ∂projected p I (D.leafMeasure ha φ P r) := by
  let f := q ∘ invFunOn p I
  let g := p ∘ invFunOn q I
  have hm : MapsTo (invFunOn p I) (p '' I) I := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [hp'.leftInvOn_invFunOn hx]
  have hn : MapsTo (invFunOn q I) (q '' I) I := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [hq'.leftInvOn_invFunOn hx]
  have hin : InvOn g f (p '' I) (q '' I) := by
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      simp only [f,g,comp_apply,hp'.leftInvOn_invFunOn hx,hq'.leftInvOn_invFunOn hx]
    rintro _ ⟨x,hx,rfl⟩
    simp only [f,g,comp_apply,hp'.leftInvOn_invFunOn hx,hq'.leftInvOn_invFunOn hx]
  have hZ : MeasurableSet (p '' Z) := by
    have k := (hp.measurableEmbedding hi.measurableSet hp').measurableSet_image'
      (measurable_subtype_coe hz)
    rwa [image_domRestrict,inter_eq_self_of_subset_left he] at k
  have hT : ∀ z ∈ p '' I, A.Tracks (D.point z) (E.point (f z)) ((s ∘ invFunOn p I) z) a R := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [f,comp_apply,hp'.leftInvOn_invFunOn hx] using ht x hx
  have hh := h.interval_transport hφ hα hr hu hτ hD hE
    (hw.isPreconnected.image p hp).ordConnected ((mapsTo_image q I).comp hm)
    ((mapsTo_image p I).comp hn) hin (hq.comp (label_inverse hi hp hp') hm)
    (hp.comp (label_inverse hi hq hq') hn) (hs.comp (label_inverse hi hp hp') hm)
    (fun _ hx => hl _ (hm hx)) hR hT hZ (image_mono he)
  have hf : f '' (p '' Z) = q '' Z := by
    rw [show f = q ∘ invFunOn p I from rfl,image_comp,hp'.invFunOn_image he]
  rw [hf,projected_integral hi.measurableSet hp hp' _ he] at hh
  rw [projected_on hi.measurableSet hq hq' _ hz he,hh]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hz] with x hx
  simp only [density,comp_apply,hp'.leftInvOn_invFunOn (he hx)]

end Flows.Anosov.Flow.LeafDistance

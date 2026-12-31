module

public import Flows.Anosov.Equilibrium.AppendixArcInteriors

/-! # Conformality in unstable arclength coordinates -/

@[expose] public section
open Set Real Metric Filter MeasureTheory Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a r R L α K P δ τ : ℝ} {φ : M → ℝ} {c B : ℝ≥0∞} {ha : 0 < a}
    {D E : LeafDistance A ℝ a} {f g s : ℝ → ℝ} {W V Z : Set ℝ}

/-- Transport on an interval.
The source interval may have either, both or neither endpoint. -/
theorem MassBounds.interval_transport
    (h : MassBounds {D : LeafDistance A ℝ a | D.UnitLine} ha φ P r δ τ c B)
    (hφ : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t))
    (hτ : 0 < τ) (hD : D.UnitLine) (hE : E.UnitLine)
    (hw : OrdConnected W) (hf : MapsTo f W V) (hg : MapsTo g V W)
    (hi : InvOn g f W V) (h₁ : ContinuousOn f W) (h₂ : ContinuousOn g V)
    (hs : ContinuousOn s W) (hl : ∀ p ∈ W, s p ≤ L) (hR : 0 ≤ R)
    (ht : ∀ p ∈ W, A.Tracks (D.point p) (E.point (f p)) (s p) a R)
    (hz : MeasurableSet Z) (he : Z ⊆ W) :
    E.leafMeasure ha φ P r (f '' Z) =
      ∫⁻ p in Z, ENNReal.ofReal (exp (D.density E φ P f s p)) ∂D.leafMeasure ha φ P r := by
  exact h.holonomy hφ hα hr (translated_lines hu) hτ (unit_chords A) hD hE
    isOpen_interior isOpen_interior (map_interiors hf h₁ hi.1.injOn)
    (map_interiors hg h₂ hi.2.injOn)
    ⟨fun _ hp => hi.1 (interior_subset hp),fun _ hp => hi.2 (interior_subset hp)⟩
    (h₁.mono interior_subset) (h₂.mono interior_subset) (hs.mono interior_subset)
    (fun p hp => hl p (interior_subset hp)) hR (fun p hp => ht p (interior_subset hp))
    hz ((countable_endpoints hw).mono (sdiff_subset_sdiff_left he))

/-- For Definition A.2 and Lemma A.3. A strong stable segment.
Estimate the ambient separation by length on a line in reverse time. -/
theorem stable_segment {p q : M} {σ x y : ℝ} (S : LeafDistance A.backward ℝ a)
    (hx : S.point x = A.act σ p) (hy : S.point y = q) (hl : dist x y ≤ R) :
    A.Tracks p q σ a R := by
  intro b hb
  have k := (S.ambient (-b) y x).trans (S.contract (-b) 0 (neg_nonpos.mpr hb) y x)
  rw [backward_act,neg_neg,hy,hx,A.add,zero_sub,neg_neg,S.initial,dist_comm y x,mul_comm] at k
  exact k.trans (mul_le_mul_of_nonneg_right hl (exp_pos _).le)

end Flows.Anosov.Flow.LeafDistance

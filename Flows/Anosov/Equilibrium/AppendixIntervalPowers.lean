module

public import Flows.Anosov.Equilibrium.AppendixCoordinateMass

/-! # Interval comparisons in the original labels of a flow box -/

@[expose] public section
open Set Filter MeasureTheory Real Metric Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a r t : ℝ} {D : LeafDistance A ℝ a}
open Equilibrium Transverse
variable {φ : M → ℝ} {α K P δ τ : ℝ} {C : Set (LeafDistance A ℝ a)}
    {c B : ℝ≥0∞}
variable {I : Set ℝ} {ν : Measure ℝ} {p : ℝ → ℝ} {l L : ℝ}
variable [IsFiniteMeasure ν]

/-- Interval powers for a plaque in fixed labels.
Only masses of closed intervals are needed to transfer the estimates.
In particular endpoints need no preliminary null set argument. -/
theorem MassBounds.interval_powers {ha : 0 < a} (h : MassBounds C ha φ P r δ τ c B)
    (hφ : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hc : Translated C) (hτ : 0 < τ) (hD : D ∈ C) (ht : D.ArcTranslation)
    (hp : LabelArc p I l L)
    (hm : ∀ x ∈ I, ∀ y ∈ I, x ≤ y →
      ν.real (Icc x y) = (D.leafMeasure ha φ P r).real (p '' Icc x y)) :
    IntervalBounds ν I := by
  have hl := hp.lower
  have hL := hp.upper
  obtain ⟨d,k,hd,hk,g⟩ := h.nested hφ hα hr hc hτ
    (show 0 < l/(16*L) by positivity)
  suffices ShortMass ν I (d/L) k from this.bounds hp.compact hp.interval (by positivity) hk
  intro x hx y hy hxy hsmall u v hu hv hs
  have huv : u < v := by linarith
  have hi := hp.interval.out hx hy
  have hu' := hi (show u ∈ Icc x y from ⟨hu,huv.le.trans hv⟩)
  have hv' := hi (show v ∈ Icc x y from ⟨hu.trans huv.le,hv⟩)
  obtain ⟨z,h₁,h₂⟩ := hp.center hx hy hxy hu hv hs
  rw [hm u hu' v hv' huv.le,hm x hx y hy hxy.le]
  exact g D hD ht z (L*(y-x)) (mul_pos hL (sub_pos.mpr hxy))
    ((mul_comm L _).le.trans ((lt_div_iff₀ hL).mp hsmall).le) _ _
    (hp.image hx hy hxy.le).1.measurableSet (hp.image hu' hv' huv.le).1.measurableSet
    (image_mono (Icc_subset_Icc hu hv)) h₁ h₂

end Flows.Anosov.Flow.LeafDistance

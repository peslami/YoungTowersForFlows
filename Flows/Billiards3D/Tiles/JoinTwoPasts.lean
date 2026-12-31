import Flows.Billiards3D.Tiles.JoinPastMass

/-! # Lower bounds for a product of three measures -/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u x v : Plane} {b w : ℝ}

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y}

/-- Mass of a condition on the two pasts.
For each fixed triple outside a null set, every pair of points in
the two selected past sets satisfies the condition. -/
theorem past_tests [IsFiniteMeasure ν] (hu : μ univ = 1)
    {s t : Set Y} {a : ℝ≥0∞} (hs : a ≤ ν s) (ht : a ≤ ν t)
    {P : X → Y → Y → Prop}
    (h : ∀ᵐ p ∂μ, ∀ y ∈ s, ∀ z ∈ t, P p y z) :
    a*a ≤ (μ.prod (ν.prod ν)) {p | P p.1 p.2.1 p.2.2} := by
  let W := {p | ∀ y ∈ s, ∀ z ∈ t, P p y z}
  have hm : 1 ≤ μ W := by
    rw [← hu]
    exact measure_mono_ae (h.mono fun _ hp _ => hp)
  have hi : W ×ˢ (s ×ˢ t) ⊆ {p : X × Y × Y | P p.1 p.2.1 p.2.2} :=
    fun _ hx => hx.1 _ hx.2.1 _ hx.2.2
  apply le_trans _ (measure_mono hi)
  rw [Measure.prod_prod,Measure.prod_prod]
  exact le_trans (mul_le_mul' hs ht) (le_mul_of_one_le_left' hm)

/-- The second future stays in the given product.
The starting future is fixed, and the restriction on increments may
depend on it. -/
theorem triples_inside {R : Set (X × X)} {I : Set X}
    (hi : MeasurableSet I) (z : X) :
    ∀ᵐ p ∂triples (μ.restrict I) R z, p.2.1 ∈ I := by
  have hf : Measurable (fun t : X => (z,t,(1:ℝ))) := by fun_prop
  exact (ae_map_iff hf.aemeasurable (measurable_snd.fst hi)).2
    (Measure.ae_smul_measure (ae_restrict_of_ae (ae_restrict_mem hi)) _)

end Flows.Billiards3D.Section

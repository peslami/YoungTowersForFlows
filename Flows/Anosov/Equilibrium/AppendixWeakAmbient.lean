module

public import Flows.Anosov.Equilibrium.AppendixWeakDomain

/-! # The local product identity for ambient Borel sets -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flows.Anosov.Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U : Passage.Box A} {a t x y j : ℝ}

namespace ProductFamilies
variable (H : ProductFamilies A φ P)

/-- Restricting three successive integrations.
The second measure depends on the time. The first depends on both time and
stable label. No product assumption on those measures is used. -/
theorem iterated_indicator {I J L : Set ℝ}
    (hi : MeasurableSet I) (hj : MeasurableSet J) (hl : MeasurableSet L)
    (σ : ℝ → Measure ℝ) (ν : ℝ → ℝ → Measure ℝ) (v : Coordinates → ℝ≥0∞) :
    (∫⁻ t, ∫⁻ y, ∫⁻ x, ((I ×ˢ J) ×ˢ L).indicator v ((x,y),t) ∂ν t y ∂σ t) =
      ∫⁻ t in L, ∫⁻ y in J, ∫⁻ x in I, v ((x,y),t) ∂ν t y ∂σ t := by
  rw [← lintegral_indicator hl]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ L
  · rw [indicator_of_mem ht,← lintegral_indicator hj]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ J
    · rw [indicator_of_mem hy,← lintegral_indicator hi]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ I <;> simp [hx,hy,ht]
    simp [hy]
  simp [ht]

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {c : ℝ} {H}

/-- For Lemma A.4. The equilibrium measure in a box.
A strong stable arc at first label j generates the weak stable plaque over
the chosen time interval. Integrate first along the strong unstable plaque
through its translated point, then along that stable arc, then in time.
The transverse intervals and time interval may be replaced by Borel subsets. -/
theorem WeakProduct.ambient (h : H.WeakProduct μ U c) (hc : 0 < c) (hj : j ∈ labels U)
    (E : ∀ t : ℝ, A.backward.LiftedArc H.G.a (labels U)
      (fun y => A.act t ((outer_origin U).oS j y)))
    (ν : ℝ → ℝ → Measure ℝ) (hν : ∀ t, H.WeakSlices U j t (ν t))
    {I J L : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J) (hL : MeasurableSet L)
    (hi : I ⊆ labels U) (hk : J ⊆ labels U)
    (ht : MapsTo (shiftHeight (uncurry (outer_origin U).u) ∘ fromPlaque U j)
      ((I ×ˢ J) ×ˢ L) U.b.target)
    {Z : Set M} (hz : MeasurableSet Z) (hs : Z ⊆ plaquePoint U j '' ((I ×ˢ J) ×ˢ L)) :
    μ Z = ENNReal.ofReal c *
      ∫⁻ t in L, ∫⁻ y in J, ∫⁻ x in I, Z.indicator
        (fun z => ENNReal.ofReal (exp (A.omegaMinus φ P (A.act t ((outer_origin U).oS j y)) z 0)))
        (plaquePoint U j ((x,y),t)) ∂ν t y ∂(E t).mass H.G.ha φ P H.G.r := by
  let S := (I ×ˢ J) ×ˢ L
  have hm : MapsTo Prod.fst S (labels U ×ˢ labels U) := fun _ hx => prod_mono hi hk hx.1
  have he := h j hj E ν hν _ (plaque_preimage hj ((hI.prod hJ).prod hL) hm hz)
    (hm.mono_left inter_subset_left) (ht.mono_left inter_subset_left)
  have hu : plaquePoint U j '' (S ∩ plaquePoint U j ⁻¹' Z) = Z := by
    rw [image_inter_preimage,inter_eq_self_of_subset_right hs]
  let v := fun w : Coordinates => Z.indicator
    (fun z => ENNReal.ofReal (exp (A.omegaMinus φ P
      (A.act w.2 ((outer_origin U).oS j w.1.2)) z 0))) (plaquePoint U j w)
  change μ (plaquePoint U j '' (S ∩ plaquePoint U j ⁻¹' Z)) = _ at he
  rw [hu] at he
  rw [he,← iterated_indicator hI hJ hL (fun t => (E t).mass H.G.ha φ P H.G.r) ν v,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro b
  unfold weakIntegral
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  by_cases hb : ((x,y),b) ∈ S
  · by_cases hx : plaquePoint U j ((x,y),b) ∈ Z
    · rw [indicator_of_mem (show ((x,y),b) ∈ S ∩ plaquePoint U j ⁻¹' Z from ⟨hb,hx⟩),
        indicator_of_mem hb,ENNReal.ofReal_mul hc.le]
      unfold v
      rw [indicator_of_mem hx]
      rfl
    rw [indicator_of_notMem (show ((x,y),b) ∉ S ∩ plaquePoint U j ⁻¹' Z from
      fun h => hx h.2),indicator_of_mem hb]
    unfold v
    rw [indicator_of_notMem hx,mul_zero]
  rw [indicator_of_notMem (show ((x,y),b) ∉ S ∩ plaquePoint U j ⁻¹' Z from
    fun h => hb h.1),indicator_of_notMem hb,mul_zero]

end ProductFamilies
end Flows.Anosov.Equilibrium

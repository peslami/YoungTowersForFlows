module

public import Flows.Anosov.Equilibrium.AppendixWeakEmbedding

/-! # Integration on the embedded transversal -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flows.Anosov.Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U : Passage.Box A} {a t x y j k : ℝ}

namespace ProductFamilies
variable (H : ProductFamilies A φ P)

variable [MeasurableSpace M] [BorelSpace M] {W : Set (ℝ × ℝ)}

/-- The weak stable measure as an integral of stable measures.
For a fixed time intersect the translated stable arc with the given Borel set. -/
theorem stable_mass (hj : j ∈ labels U) (hw : MeasurableSet W)
    (hl : MapsTo Prod.fst W (labels U)) (ht : Crosses U j W)
    (E : ∀ t : ℝ, A.backward.LiftedArc H.G.a (labels U)
      (fun y => A.act t ((outer_origin U).oS j y)))
    {Z : Set M} (hz : MeasurableSet Z) :
    H.stableMeasure U j W Z =
      ∫⁻ t, (E t).mass H.G.ha φ P H.G.r
        {y | (y,t) ∈ W ∧ A.act t ((outer_origin U).oS j y) ∈ Z} := by
  classical
  have he : ContinuousOn ((outer_origin U).oS j) (labels U) := by
    simpa only [A.zero] using (E 0).continuous
  have hc : ContinuousOn (stableChart U j) W := A.joint.comp_continuousOn
    (continuous_snd.continuousOn.prodMk (he.comp continuous_fst.continuousOn hl))
  let e := W.piecewise (stableChart U j) (fun _ => U.b.symm 0)
  have hm : Measurable e := hc.measurable_piecewise continuousOn_const hw
  have hi : W ∩ stableChart U j ⁻¹' Z = W ∩ e ⁻¹' Z := by
    ext z
    by_cases h : z ∈ W <;> simp [e,h]
  have hs : MeasurableSet (W ∩ stableChart U j ⁻¹' Z) := hi ▸ hw.inter (hz.preimage hm)
  rw [← lintegral_indicator_one hz,H.stable_integral hj hw hl ht,← lintegral_indicator hw]
  refine Eq.trans ?_ (H.weak_sections hj E hs)
  rw [← lintegral_indicator_one hs]
  apply lintegral_congr
  intro z
  by_cases h : z ∈ W <;> by_cases k : stableChart U j z ∈ Z <;> simp [h,k]

/-- Integral over the unstable plaque through a point.
The second label and the time are read from the stable transversal.
The point itself is used in the backward logarithmic weight. -/
def throughPoint (U : Passage.Box A) (φ : M → ℝ) (P j : ℝ)
    (ν : ℝ → ℝ → Measure ℝ) (I : Set ℝ) (Z : Set M) (p : M) :=
  let z := stableRead U j p
  ∫⁻ x in I, Z.indicator (fun q => ENNReal.ofReal (exp (A.omegaMinus φ P p q 0)))
    (plaquePoint U j ((x,z.1),z.2)) ∂ν z.2 z.1

omit [MeasurableSpace M] [BorelSpace M] in
/-- Restriction of an unstable slice.
Apply the Borel condition on the ambient set after restricting the first label. -/
theorem slice_restrict {I J L : Set ℝ} (hI : MeasurableSet I)
    (ht : Crosses U j (J ×ˢ L)) (ν : ℝ → ℝ → Measure ℝ) (Z : Set M) (z : ℝ × ℝ) :
    innerPlaque U φ P j ν (((I ×ˢ J) ×ˢ L) ∩ plaquePoint U j ⁻¹' Z) z =
      (J ×ˢ L).indicator (fun w => throughPoint U φ P j ν I Z (stableChart U j w)) z := by
  by_cases hz : z ∈ J ×ˢ L
  · rw [indicator_of_mem hz,throughPoint]
    simp only [ht.left hz]
    rw [innerPlaque,← lintegral_indicator hI]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ I <;> by_cases hp : plaquePoint U j ((x,z.1),z.2) ∈ Z <;>
      simp [hz.1,hz.2,hx,hp,stableChart]
  rw [indicator_of_notMem hz,innerPlaque,← lintegral_zero (μ := ν z.2 z.1)]
  apply lintegral_congr
  intro x
  exact indicator_of_notMem (show ((x,z.1),z.2) ∉ ((I ×ˢ J) ×ˢ L) ∩ plaquePoint U j ⁻¹' Z from
    fun h => hz ⟨h.1.1.2,h.1.2⟩) _

variable {H} {μ : Measure M} {c : ℝ}

/-- Local product over a crossing weak stable plaque.
The outer integration is against the weak stable measure on the manifold.
For each point p of that plaque the inner integral is over the unstable
arc through p, restricted to the ambient Borel set. -/
theorem WeakProduct.embedded (h : H.WeakProduct μ U c) (hc : 0 < c)
    (hj : j ∈ labels U) {ν : ℝ → ℝ → Measure ℝ}
    (hν : ∀ t, H.WeakSlices U j t (ν t))
    {I J L : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J) (hL : MeasurableSet L)
    (hi : I ⊆ labels U) (hk : J ⊆ labels U) (hw : Crosses U j (J ×ˢ L))
    (ht : MapsTo (shiftHeight (uncurry (outer_origin U).u) ∘ fromPlaque U j)
      ((I ×ˢ J) ×ˢ L) U.b.target)
    {Z : Set M} (hz : MeasurableSet Z) (hs : Z ⊆ plaquePoint U j '' ((I ×ˢ J) ×ˢ L)) :
    μ Z = ENNReal.ofReal c *
      ∫⁻ p, throughPoint U φ P j ν I Z p ∂H.stableMeasure U j (J ×ˢ L) := by
  have hm : MapsTo Prod.fst ((I ×ˢ J) ×ˢ L) (labels U ×ˢ labels U) :=
    fun _ hx => prod_mono hi hk hx.1
  have he := h.double hc hj hν (plaque_preimage hj ((hI.prod hJ).prod hL) hm hz)
    (hm.mono_left inter_subset_left) (ht.mono_left inter_subset_left)
  rw [image_inter_preimage,inter_eq_self_of_subset_right hs] at he
  rw [he,H.stable_integral hj (hJ.prod hL) (fun _ hy => hk hy.1) hw,← lintegral_indicator (hJ.prod hL)]
  exact congrArg (ENNReal.ofReal c * ·) (lintegral_congr (slice_restrict hI hw ν Z))

end ProductFamilies
end Flows.Anosov.Equilibrium

module

public import Flows.Anosov.Equilibrium.AppendixWeakSlide

/-! # The weak stable holonomy formula -/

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

/-- Logarithmic weight of the weak stable holonomy.
Both ends are points in the same strong unstable plaque. -/
def slideCost (U : Passage.Box A) (φ : M → ℝ) (P j k : ℝ) (z : ℝ × ℝ) :=
  let R := outer_origin U
  A.omegaMinus φ P (A.act z.2 (R.oS j z.1))
    (A.act (slide U j k z).2 (R.oS k z.1)) 0

/-- Pointwise ratio of the two weak stable densities.
Change the reference point on the common horizontal arc. -/
theorem slide_density (hj : j ∈ labels U) (hk : k ∈ labels U)
    (hφ : HolderControl φ α K) (hα : 0 < α) (P : ℝ) (z : ℝ × ℝ) :
    weakDensity U φ P k (slide U j k z) =
      weakDensity U φ P j z * ENNReal.ofReal (exp (slideCost U φ P j k z)) := by
  rcases z with ⟨y,t⟩
  by_cases hy : y ∈ labels U
  · obtain ⟨a,r,ha,hr,h⟩ := outer_tracking U
    let b := plaqueTime U j t y
    let R := outer_origin U
    have he := reference_cost (h _ hj _ hy).2 (h _ hk _ hy).2 hφ hα ha hr.le P b
    have ht : A.backward.Tracks (R.oU k y) (A.act b (R.oU k y)) (-b) a 0 := by
      simpa only [backward_act,neg_neg] using A.backward.tracks_act (R.oU k y) (-b) a
    have hu := Tracks.minus_cocycle (σ := 0) (τ := b)
      (by rw [neg_zero]; exact (h _ hk _ hy).2 :
        A.backward.Tracks (R.oU 0 y) (R.oU k y) (-0) a r)
      ht hφ hα ha hr.le le_rfl P
    rw [zero_add] at hu
    rw [← hu] at he
    have hz : (y,t) ∈ labels U ×ˢ (univ : Set ℝ) := ⟨hy,mem_univ _⟩
    have hw : slide U j k (y,t) ∈ labels U ×ˢ (univ : Set ℝ) := ⟨hy,mem_univ _⟩
    simp only [weakDensity,indicator_of_mem hz,indicator_of_mem hw,slideCost,
      show (slide U j k (y,t)).1 = y from rfl,stable_point,slide_height hy]
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,he]
  simp [weakDensity,slide,hy]

/-- Holonomy of weak stable measures.
Translate the time fiber, keeping the stable label fixed, and integrate
the exponential of the backward weight at zero shift. -/
theorem holonomy (hj : j ∈ labels U) (hk : k ∈ labels U)
    {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) :
    H.weakMeasure U k (slide U j k '' S) =
      ∫⁻ z in S, ENNReal.ofReal (exp (slideCost U φ P j k z)) ∂H.weakMeasure U j := by
  obtain ⟨_,_,hα,hφ⟩ := H.regular
  have hm := slide_embedding hj hk
  rw [weakMeasure,withDensity_apply _ (hm.measurableSet_image' hs),
    ← (H.slide_preserves hj hk).setLIntegral_comp_emb hm,weakMeasure,restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (H.weak_density_meas hj)]
  · exact lintegral_congr (slide_density hj hk hφ hα P)
  apply ae_of_all
  intro z
  by_cases hz : z ∈ labels U ×ˢ (univ : Set ℝ)
  · rw [weakDensity,indicator_of_mem hz]
    exact ENNReal.ofReal_lt_top
  rw [weakDensity,indicator_of_notMem hz]
  exact ENNReal.zero_lt_top

end ProductFamilies
end Flows.Anosov.Equilibrium

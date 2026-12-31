module

public import Flows.Anosov.Sections.SectionSubarc

/-! # Distance bounds along unstable arcs -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.UnstableSegment
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ : ℝ → M} {a b x y : ℝ}

/-- Distance is bounded by the increment of length.
The parameter interval includes both endpoints, also when they coincide. -/
theorem dist_le (h : A.UnstableSegment γ a b) (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    dist (γ x) (γ y) ≤ A.arcCoord γ a y - A.arcCoord γ a x := by
  let := A.metric
  have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hg : ContMDiffOn I₁ I₃ 1 γ (Icc x y) :=
    fun z hz => (h.smooth z (hs hz)).contMDiffWithinAt
  have he : edist (γ x) (γ y) ≤ pathELength I₃ γ x y := by
    rw [A.distance.out]
    exact riemannianEDist_le_pathELength hg rfl rfl hxy
  rw [edist_dist,pathELength_eq_lintegral_mfderiv_Ioo] at he
  apply (ENNReal.ofReal_le_ofReal_iff
    (sub_nonneg.mpr (h.coord_strict.monotoneOn hx hy hxy))).mp
  have hi := ((h.speed_continuous.mono hs).integrableOn_Icc (μ := volume)).mono_set
    Ioo_subset_Icc_self
  rw [h.difference hx hy,arcCoord,intervalIntegral.integral_of_le hxy,
    integral_Ioc_eq_integral_Ioo,ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun z => A.len_nonneg _ _)]
  refine he.trans (le_of_eq ?_)
  exact lintegral_congr (fun _ => (ofReal_norm _).symm)

end Flows.Anosov.Flow.UnstableSegment

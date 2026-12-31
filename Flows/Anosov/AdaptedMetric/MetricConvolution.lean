module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Smoothing local coefficients with their first derivatives -/

@[expose] public section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped Topology Convolution ContDiff
noncomputable section
namespace Flows.Anosov.Smoothing
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {ε : ℝ}

/-- Smooth a compactly supported map and its derivative
using the same convolution kernel. -/
theorem approximate (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x, dist (g x) (f x) ≤ ε ∧
      dist (fderiv ℝ g x) (fderiv ℝ f x) ≤ ε := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hd := hf.continuous_fderiv one_ne_zero
  obtain ⟨r,hr,h⟩ := uniformContinuous_iff.mp
    (hk.uniformContinuous_of_continuous hf.continuous) ε hε
  obtain ⟨s,hs,k⟩ := uniformContinuous_iff.mp
    ((hk.fderiv ℝ).uniformContinuous_of_continuous hd) ε hε
  let φ : ContDiffBump (0 : E) :=
    ⟨min r s / 2, min r s, half_pos (lt_min hr hs), half_lt_self (lt_min hr hs)⟩
  let g := φ.normed μ ⋆[lsmul ℝ ℝ, μ] f
  have he : fderiv ℝ g = φ.normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ f := by
    funext x
    exact (hk.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
      (φ.integrable_normed (μ := μ)).locallyIntegrable hf x).fderiv
  refine ⟨g, φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    hf.continuous.locallyIntegrable, fun x => ⟨?_,?_⟩⟩
  · exact φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
      (fun y hy => (h ((mem_ball.mp hy).trans_le (min_le_left r s))).le)
  · rw [he]
    exact φ.dist_normed_convolution_le hd.aestronglyMeasurable
      (fun y hy => (k ((mem_ball.mp hy).trans_le (min_le_right r s))).le)

/-- A single neighborhood works for all approximations
and for every locally defined coefficient with the same domain. -/
theorem approximate_near {U : Set E} {x : E} (hu : IsOpen U) (hx : x ∈ U) :
    ∃ W ∈ 𝓝 x, W ⊆ U ∧ ∀ f : E → F, ContDiffOn ℝ 1 f U → ∀ ε : ℝ, 0 < ε →
      ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ y ∈ W, dist (g y) (f y) ≤ ε ∧
        dist (fderiv ℝ g y) (fderiv ℝ f y) ≤ ε := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
  let φ : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨ball x φ.rIn, ball_mem_nhds _ φ.rIn_pos,
    (ball_subset_closedBall.trans (closedBall_subset_closedBall φ.rIn_lt_rOut.le)).trans h,
    fun f hf ε hε => ?_⟩
  have hc : ContDiff ℝ 1 (⇑φ • f) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact φ.contDiffAt.smul (hf.contDiffAt (hu.mem_nhds hy))
    · have hn : y ∉ tsupport φ := by rw [φ.tsupport_eq]; exact fun hy' => hy (h hy')
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with z hz
      simp [hz]
  obtain ⟨g,hg,hg'⟩ := approximate hc φ.hasCompactSupport.smul_right hε
  refine ⟨g,hg, fun y hy => ?_⟩
  have he : (⇑φ • f) =ᶠ[𝓝 y] f := by
    filter_upwards [φ.eventuallyEq_one_of_mem_ball hy] with z hz
    simp [hz]
  simpa only [he.eq_of_nhds,he.fderiv_eq] using hg' y

end Flows.Anosov.Smoothing
end

module

public import Flows.Anosov.Characterization.MixingConverse
public import Mathlib.Geometry.Manifold.BumpFunction

/-! # Smooth correlations and passages between open sets -/

@[expose] public section
open Set MeasureTheory Filter Manifold Flows.Framework
open scoped ContDiff Topology ENNReal
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M] [BorelSpace M]
    {A : Flow M} {μ : Measure M} [Measure.IsOpenPosMeasure μ]

/-- For Theorem B. A smooth test in an open set.
Choose a bump equal to one at a point of the open set.
Full support makes its integral strictly positive. -/
theorem smooth_open_test [IsManifold I₃ ∞ M] [IsFiniteMeasure μ]
    {U : Set M} (hU : IsOpen U) (hu : U.Nonempty) :
    ∃ f : M → ℝ, ContMDiff I₃ 𝓘(ℝ) ∞ f ∧ tsupport f ⊆ U ∧
      (∀ x, 0 ≤ f x) ∧ 0 < ∫ x, f x ∂μ := by
  obtain ⟨p,hp⟩ := hu
  obtain ⟨f,_,hs⟩ := (SmoothBumpFunction.nhds_basis_tsupport
    (I := I₃) p).mem_iff.mp (hU.mem_nhds hp)
  have hi : Integrable (f : M → ℝ) μ :=
    Integrable.of_bound f.continuous.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg f.nonneg]; exact f.le_one)
  exact ⟨f,f.contMDiff,hs,fun _ => f.nonneg,
    integral_pos_of_integrable_nonneg_ne_zero f.continuous hi (fun _ => f.nonneg)
      (x := p) f.c_mem_support⟩

/-- For Theorem B. Convergence for smooth real observables.
For each pair of open sets use just the two corresponding bumps.
Their correlation tends to zero, so the integral of the product is
positive at every sufficiently large time. -/
theorem top_of_smooth [IsFiniteMeasure μ]
    (h : ∀ f g : M → ℝ, ContMDiff I₃ 𝓘(ℝ) ∞ f → ContMDiff I₃ 𝓘(ℝ) ∞ g →
      Tendsto (correlation A.borelFlow μ f g) atTop (𝓝 0)) : A.TopMixing := by
  let := A.smooth
  intro U V hU hu hV hv
  obtain ⟨f,hf,hs,_,hi⟩ := smooth_open_test (μ := μ) hU hu
  obtain ⟨g,hg,ht,_,hj⟩ := smooth_open_test (μ := μ) hV hv
  apply eventually_atTop.1
  filter_upwards [(h f g hf hg).eventually_const_lt (neg_lt_zero.mpr (mul_pos hi hj))] with t hb
  by_contra! hn
  have he : (fun x => f x * g (A.borelFlow.act t x)) = (fun _ => (0:ℝ)) := by
    funext x
    by_cases hx : f x = 0
    · simp [hx]
    exact mul_eq_zero.mpr (.inr (by_contra fun hy =>
      hn x (hs (subset_tsupport f hx)) (ht (subset_tsupport g hy))))
  rw [correlation,he,integral_zero,zero_sub] at hb
  exact lt_irrefl _ hb

/-- For Theorem B. One invariant measure of full support suffices. -/
theorem Invariant.top_of_smooth (hm : A.Invariant μ)
    (h : ∀ f g : M → ℝ, ContMDiff I₃ 𝓘(ℝ) ∞ f → ContMDiff I₃ 𝓘(ℝ) ∞ g →
      Tendsto (correlation A.borelFlow μ f g) atTop (𝓝 0)) : A.TopMixing := by
  let _ : IsFiniteMeasure μ := ⟨hm.1.trans_lt ENNReal.one_lt_top⟩
  exact Flow.top_of_smooth h

end Flows.Anosov.Flow

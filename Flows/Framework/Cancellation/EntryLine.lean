module

public import Flows.Framework.Cancellation.ShortNorm

/-! # Regularity and weighted norms at entry -/

@[expose] public section
open MeasureTheory Filter Function
open scoped NNReal Topology
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {u w : Profile X Y} {v : X → ℝ → ℝ} {γ C r Q a : ℝ} {j : ℕ}

/-- Lipschitz bound after changing origins.
At each fixed future `x`, the change of height is a translation.
It preserves the Lipschitz bound of the output. -/
theorem stable_output_lipschitz (T : YoungStructure ψ X Y ι) (u : Profile X Y)
    (Q : ℝ) (j : ℕ) (x : X) :
    ∃ K : ℝ≥0, LipschitzWith K ((T.atStable (u.output Q j)).value x) := by
  have hl := output_lipschitz (u.height_integrable x) Q j
  have hu : LipschitzWith 1 (fun s : ℝ => s + T.B.shift x u.past) :=
    LipschitzWith.of_dist_le_mul fun s t => by simp
  have he : (T.atStable (u.output Q j)).value x =
      heightOutput Q j (u.value x) ∘ (fun s => s + T.B.shift x u.past) := by
    funext s
    simp only [atStable,Profile.output_eq,Profile.output_past,comp_apply]
  rw [he]
  exact ⟨_,hl.comp hu⟩

/-- Lipschitz entry profile.
At index zero, subtract the reference output after its own change
of origin. At a positive index the first output suffices. -/
theorem entry_lipschitz (T : YoungStructure ψ X Y ι) (u w : Profile X Y)
    (Q : ℝ) (j : ℕ) (x : X) : ∃ K : ℝ≥0, LipschitzWith K (T.entry u w Q j x) := by
  obtain ⟨K,hk⟩ := stable_output_lipschitz T u Q j x
  unfold entry
  by_cases hj : j = 0
  · obtain ⟨L,hl⟩ := stable_output_lipschitz T w Q 0 x
    simp only [ite_eq_left hj]
    exact ⟨_,hk.sub ((lipschitzWith_smul (u.mass T.ν)).comp hl)⟩
  simp only [ite_eq_right hj,sub_zero]
  exact ⟨K,hk⟩

/-- Sobolev representative at entry.
The Lipschitz estimate gives absolute continuity on each compact
interval, so the original entry profile serves as its own representative. -/
theorem entry_sobolev (hv : EntryEstimates T (T.entry u w Q j) γ C r) (x : X) :
    ∃ h : SobolevLine (T.entry u w Q j x), h.value = T.entry u w Q j x := by
  obtain ⟨_,hl⟩ := entry_lipschitz T u w Q j x
  exact ⟨⟨_,EventuallyEq.rfl,fun _ _ => hl.lipschitzOnWith.absolutelyContinuousOnInterval,
    (memLp_two_iff_integrable_sq hl.continuous.measurable.aestronglyMeasurable).mpr
      (hv.height x).2.1,
    (memLp_two_iff_integrable_sq (measurable_deriv _).aestronglyMeasurable).mpr
      (hv.regular.2.1 x).2.1⟩,rfl⟩

/-- Support of the entry derivative.
Outside the closed interval of radius `C`, the profile is locally zero. -/
theorem EntryEstimates.deriv_support (hv : EntryEstimates T v γ C r) (x : X)
    (s : ℝ) (hs : C < |s|) : deriv (v x) s = 0 := by
  have he : v x =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hs)]
      with y hy using hv.support x y (show C < |y| from hy).le
  simp [he.deriv_eq]

/-- Exponential weight on a bounded interval.
The weight on the support is at most its value at the radius `C`. -/
theorem weighted_of_support {f : ℝ → ℝ} {K : ℝ} (hm : Measurable f) (hf : HeightBound f K)
    (hs : ∀ s, C < |s| → f s = 0) (ha : 0 ≤ a) :
    WeightedHeight f a 0 (Real.exp (a*C)*K) := by
  have hu := hf.scale (a := Real.exp (a*C)) (L := Real.exp (a*C)*K)
    (by rw [abs_of_pos (Real.exp_pos _)])
  refine HeightBound.majorize (by fun_prop) hu.2.1 (fun s => ?_) hu.1 hu.2.2
  simp only [add_zero,mul_pow]
  rcases le_or_gt |s| C with h | h
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ha)) 2) (sq_nonneg _)
  simp [hs s h]

/-- Weighted entry bounds.
The same exponential factor applies to the value and the height
derivative, with the scale loss `1/r` only for the derivative. -/
theorem EntryEstimates.weighted (hv : EntryEstimates T v γ C r) (ha : 0 ≤ a) (x : X) :
    WeightedHeight (v x) a 0 (Real.exp (a*C)*C) ∧
      WeightedHeight (deriv (v x)) a 0 (Real.exp (a*C)*(C/r)) :=
  ⟨weighted_of_support (hv.measurable.comp (measurable_const.prodMk measurable_id))
    (hv.height x) (fun s hs => hv.support x s hs.le) ha,
    weighted_of_support (measurable_deriv _) (hv.regular.2.1 x) (hv.deriv_support x) ha⟩

end
end Flows.Framework.YoungStructure.Realization

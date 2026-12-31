module

public import Flows.Anosov.Equilibrium.AppendixUnitLine
public import Flows.Anosov.Sections.SectionArcDistance

/-! # Intrinsic distance of transported unstable lines -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a : ℝ} {γ : ℝ → M} {x y : ℝ}

/-- Complete regular parametrization.
Require a regular unstable segment on every nontrivial compact interval. -/
def RegularCurve (A : Flow M) (γ : ℝ → M) :=
  ∀ x y, x < y → A.UnstableSegment γ x y

/-- Translation of a regular parametrization.
Retain the original parameter under the action. -/
theorem RegularCurve.translate (h : A.RegularCurve γ) (t : ℝ) :
    A.RegularCurve (A.act t ∘ γ) :=
  fun _ _ hxy => (h _ _ hxy).transport t

/-- Distance in the length coordinate.
Rebase the integral at the first endpoint without assuming that both parameters are positive. -/
theorem RegularCurve.length_eq (h : A.RegularCurve γ) (hxy : x < y) :
    dist (A.arcCoord γ 0 x) (A.arcCoord γ 0 y) = A.arcCoord γ x y ∧
      dist (γ x) (γ y) ≤ A.arcCoord γ x y := by
  have hi (z : ℝ) : IntervalIntegrable (A.arcSpeed γ) volume 0 z := by
    apply ContinuousOn.intervalIntegrable
    exact (h (min 0 z - 1) (max 0 z + 1)
      (by linarith [min_le_left (0:ℝ) z,le_max_left (0:ℝ) z])).speed_continuous.mono
      (Icc_subset_Icc (by simp) (by simp))
  have he : A.arcCoord γ 0 y - A.arcCoord γ 0 x = A.arcCoord γ x y :=
    intervalIntegral.integral_interval_sub_left (hi y) (hi x)
  have hd := (h _ _ hxy).dist_le (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy.le
  rw [show A.arcCoord γ x x = 0 by simp [arcCoord],sub_zero] at hd
  exact ⟨by rw [dist_comm,Real.dist_eq,he,abs_of_nonneg (dist_nonneg.trans hd)],hd⟩

/-- Contraction of intrinsic distances.
Apply the exact ratio of lengths at an intermediate parameter to the transported curve. -/
theorem RegularCurve.contract (h : A.RegularCurve γ)
    (ha : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t))
    (s t : ℝ) (hst : s ≤ t) (hxy : x < y) :
    A.arcCoord (A.act s ∘ γ) x y ≤ exp (-a*(t-s)) * A.arcCoord (A.act t ∘ γ) x y := by
  have g := h.translate t
  obtain ⟨z,_,he⟩ := (g x y hxy).coord_ratio (-(t-s))
    (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy
  have hf : A.act (-(t-s)) ∘ (A.act t ∘ γ) = A.act s ∘ γ := by
    ext w
    simp only [Function.comp_apply,A.add,show -(t-s)+t = s by ring]
  have hz (f : ℝ → M) : A.arcCoord f x x = 0 := by simp [arcCoord]
  rw [hf,hz,hz,sub_zero,sub_zero] at he
  rw [he]
  exact mul_le_mul_of_nonneg_right (ha _ (sub_nonneg.mpr hst) _)
    (dist_nonneg.trans (g.length_eq hxy).2)

end Flows.Anosov.Flow

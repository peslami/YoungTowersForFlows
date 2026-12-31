module

public import Flows.Anosov.Geometry.HeightsFiber

/-! # Local bounds for homogeneous functions -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.Heights
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Rescaling in one fiber.
Normalize a nonzero vector to a prescribed small norm. -/
theorem stretch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (f : E → ℝ) (h₀ : f 0 = 0)
    (hm : ∀ t : ℝ, 0 < t → ∀ v, f (t • v) = t * f v)
    (hf : ∀ v : E, ‖v‖ < r → f v ≤ 1) (v : E) :
    f v ≤ (2/r) * ‖v‖ := by
  by_cases h : v = 0
  · simp [h,h₀]
  have hn := norm_pos_iff.mpr h
  let a := r/(2*‖v‖)
  have ha : 0 < a := by unfold a; positivity
  have hb : ‖a • v‖ < r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    unfold a
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < 2*‖v‖)]
    nlinarith [mul_pos hr hn]
  have hc := hf _ hb
  rw [hm a ha] at hc
  apply le_of_mul_le_mul_left _ ha
  exact hc.trans_eq (by unfold a; field_simp)

/-- Local linear estimate.
Apply continuity near the zero section and positive homogeneity. -/
theorem scale (x : M) (f : TangentBundle I₃ M → ℝ)
    (h₀ : ∀ y, f ⟨y,0⟩ = 0)
    (hm : ∀ y, ∀ t : ℝ, 0 < t → ∀ v, f ⟨y,t • v⟩ = t * f ⟨y,v⟩)
    (hc : letI := A.smooth; ContinuousAt f ⟨x,0⟩) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I₃ y, f ⟨y,v⟩ ≤ C * A.len y v := by
  let := A.smooth
  let := A.metric
  obtain ⟨r,hr,h⟩ := small_vectors A x {w | f w < 1}
    (hc (gt_mem_nhds (show f ⟨x,0⟩ < 1 by rw [h₀]; norm_num)))
  exact ⟨2/r,by positivity,h.mono fun y hy =>
    stretch hr (fun v => f ⟨y,v⟩) (h₀ y) (hm y) (fun v hv => (hy v hv).le)⟩

end Flows.Anosov.Flow.Heights

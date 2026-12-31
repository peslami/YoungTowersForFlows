module

public import Flows.Framework.Obstructions.ObstructionCutoff
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Entire height transforms and the term without a return -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    {t : X → ℝ} {R : ℝ}

/-- Bounded elapsed time.
The time need only be bounded where the coefficient is nonzero. -/
theorem integrable_transform (hf : Integrable f μ) (ht : Measurable t)
    (hs : ∀ x, f x ≠ 0 → |t x| ≤ R) (z : ℂ) :
    Integrable (fun x => Complex.exp (-z * t x) * f x) μ := by
  refine (hf.norm.const_mul (Real.exp (‖z‖ * R))).mono'
    (AEStronglyMeasurable.mul (by fun_prop) hf.aestronglyMeasurable) (.of_forall fun x => ?_)
  by_cases hx : f x = 0
  · simp [hx]
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ((Complex.norm_exp_le_exp_norm _).trans ?_) (norm_nonneg _)
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs x hx) (norm_nonneg _))

/-- Entire transform.
On a unit ball in the parameter plane one integrable function dominates all derivatives. -/
theorem differentiable_transform (hf : Integrable f μ) (ht : Measurable t)
    (hs : ∀ x, f x ≠ 0 → |t x| ≤ R) :
    Differentiable ℂ (fun z : ℂ => ∫ x, Complex.exp (-z * t x) * f x ∂μ) := by
  intro z
  let F := fun (w : ℂ) (x : X) => Complex.exp (-w * t x) * f x
  let D := fun (w : ℂ) (x : X) => Complex.exp (-w * t x) * (-(t x : ℂ)) * f x
  let B := Real.exp ((‖z‖ + 1) * R) * R
  have hd : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball z 1, HasDerivAt (fun v => F v x) (D w x) w := by
    refine .of_forall fun x w _ => ?_
    simpa [F,D] using (((hasDerivAt_id' w).neg.mul_const (t x : ℂ)).cexp.mul_const (f x))
  have hb : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball z 1, ‖D w x‖ ≤ B * ‖f x‖ := by
    refine .of_forall fun x w hw => ?_
    by_cases hx : f x = 0
    · simp [hx,D]
    have hw' : ‖w‖ ≤ ‖z‖ + 1 := norm_le_norm_add_const_of_dist_le (Metric.mem_ball.mp hw).le
    unfold D B
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    have hx' := hs x hx
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul ((Complex.norm_exp_le_exp_norm _).trans ?_) hx' (abs_nonneg _)
        (Real.exp_pos _).le) (norm_nonneg _)
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact Real.exp_le_exp.mpr (mul_le_mul hw' hx' (abs_nonneg _) (by positivity))
  have hm : AEStronglyMeasurable (D z) μ :=
    AEStronglyMeasurable.mul (by fun_prop) hf.aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (Metric.ball_mem_nhds z zero_lt_one)
    (.of_forall fun w => (integrable_transform hf ht hs w).aestronglyMeasurable)
    (integrable_transform hf ht hs z) hm hb (hf.norm.const_mul B) hd).2.differentiableAt

variable {χ : ℝ → ℝ} {c : ℝ}

/-- Entire height factor. -/
theorem Cutoff.entire (h : Cutoff χ c) (z : ℂ) :
    AnalyticAt ℂ (cutoffTransform χ) z := by
  have hi : Integrable (fun s => (χ s : ℂ)) := (h.smooth.continuous.integrable_of_hasCompactSupport h.compact (μ := volume)).ofReal
  apply Differentiable.analyticAt
  refine differentiable_transform (R := c) hi measurable_id ?_
  intro x hx
  obtain ⟨hx₀,hxc⟩ := h.inside (show χ x ≠ 0 from fun e => hx (by simp [e]))
  exact (abs_of_pos hx₀).le.trans hxc.le

/-- Ordered height coefficient.
For the term without a return the final height is at least the initial height. -/
def orderedHeights (χ : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  {q : ℝ × ℝ | q.1 ≤ q.2}.indicator (fun q => (χ q.1 : ℂ) * χ q.2) p

/-- Transform without a return.
The integral is taken before division by the mean roof. -/
def baseline (χ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ p : ℝ × ℝ, Complex.exp (-z * ↑(p.2 - p.1)) * orderedHeights χ p

/-- Integrability of the ordered coefficient. -/
theorem Cutoff.ordered (h : Cutoff χ c) : Integrable (orderedHeights χ) := by
  have hi : Integrable (fun s => (χ s : ℂ)) := (h.smooth.continuous.integrable_of_hasCompactSupport h.compact (μ := volume)).ofReal
  exact (hi.mul_prod hi).indicator (measurableSet_le measurable_fst measurable_snd)

/-- Time bound without a return. -/
theorem Cutoff.time (h : Cutoff χ c) (p : ℝ × ℝ) (hp : orderedHeights χ p ≠ 0) :
    |p.2 - p.1| ≤ c := by
  have ha := h.inside (show χ p.1 ≠ 0 from fun e => hp (by simp [orderedHeights,indicator,e]))
  have hb := h.inside (show χ p.2 ≠ 0 from fun e => hp (by simp [orderedHeights,indicator,e]))
  exact abs_le.mpr ⟨by linarith [ha.2,hb.1],by linarith [ha.1,hb.2]⟩

/-- Absolute convergence without a return. -/
theorem Cutoff.integrable_baseline (h : Cutoff χ c) (z : ℂ) :
    Integrable (fun p : ℝ × ℝ => Complex.exp (-z * ↑(p.2 - p.1)) * orderedHeights χ p) :=
  integrable_transform h.ordered (measurable_snd.sub measurable_fst) h.time z

/-- Entire term without a return. -/
theorem Cutoff.baseline_entire (h : Cutoff χ c) (z : ℂ) :
    AnalyticAt ℂ (baseline χ) z :=
  (differentiable_transform h.ordered (measurable_snd.sub measurable_fst) h.time).analyticAt z

end
end Flows.Framework.YoungStructure.Obstruction

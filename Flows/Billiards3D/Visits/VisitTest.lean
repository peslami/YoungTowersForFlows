import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # VisitTest -/

open MeasureTheory Metric Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Visits

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {Q : Set X} {r : ℝ}

/-- A Lipschitz test equal to one on the compact
cylinder and supported within its closed neighborhood. -/
def test (Q : Set X) (r : ℝ) (x : X) := max 0 (1 - r⁻¹ * infDist x Q)

omit [MeasurableSpace X] [BorelSpace X] in
/-- Test unit. -/
theorem test_unit (hr : 0 < r) (x : X) : test Q r x ∈ Icc (0:ℝ) 1 := by
  exact ⟨le_max_left _ _,max_le zero_le_one
    (sub_le_self _ (mul_nonneg (inv_pos.mpr hr).le infDist_nonneg))⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- Test positive. -/
theorem test_positive (hr : 0 < r) (hq : Q.Nonempty) {x : X} (h : 0 < test Q r x) :
    x ∈ thickening r Q := by
  rw [test,lt_max_iff] at h
  rw [mem_thickening_iff_infDist_lt hq,← inv_mul_lt_one₀ hr]
  exact sub_pos.mp (h.resolve_left (lt_irrefl _))

omit [MeasurableSpace X] [BorelSpace X] in
/-- Test lipschitz. -/
theorem test_lipschitz (Q : Set X) (hr : 0 < r) :
    LipschitzWith ⟨r⁻¹,(inv_pos.mpr hr).le⟩ (test Q r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (test Q r x) (test Q r y) ≤ r⁻¹ * dist x y
  rw [Real.dist_eq]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]
    exact mul_nonneg (inv_pos.mpr hr).le dist_nonneg
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hr),← Real.dist_eq]
  have h := (lipschitz_infDist_pt Q).dist_le_mul y x
  rw [NNReal.coe_one,one_mul,dist_comm y x] at h
  exact mul_le_mul_of_nonneg_left h (inv_pos.mpr hr).le

/-- The integral dominates the full mass of the cylinder.
The test is chosen after the neighborhood radius and the length cutoff. -/
theorem test_integral (hQ : MeasurableSet Q) (hr : 0 < r) :
    μ.real Q ≤ ∫ x, test Q r x ∂μ := by
  have hi : Integrable (test Q r) μ := Integrable.of_bound
    (test_lipschitz Q hr).continuous.measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (test_unit hr x).1]
      exact (test_unit hr x).2)
  have h : (∫ x, Q.indicator (fun _ => (1:ℝ)) x ∂μ) ≤ ∫ x, test Q r x ∂μ := by
    refine integral_mono ((integrable_const _).indicator hQ) hi ?_
    intro x
    by_cases hx : x ∈ Q
    · simp [indicator_of_mem hx,test,infDist_zero_of_mem hx]
    rw [indicator_of_notMem hx]
    exact (test_unit hr x).1
  rwa [integral_indicator hQ,setIntegral_const,smul_eq_mul,mul_one] at h

end Flows.Billiards3D.Visits

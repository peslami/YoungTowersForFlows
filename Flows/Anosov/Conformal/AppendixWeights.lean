module

public import Flows.Anosov.Visits.VisitsIntegral
public import Flows.Anosov.Visits.ReverseTime
public import Flows.Framework.Plaques.HolderEnvelope
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Weights along weak leaves -/

@[expose] public section
open Set Filter MeasureTheory Real Function Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
    {φ : M → ℝ} {α K a R P σ τ t : ℝ} {p q z : M}

/-- Logarithmic cost. Subtract pressure times elapsed time. -/
def logCost (φ : M → ℝ) (P t : ℝ) (p : M) : ℝ := Visits.total A φ t p - t * P

/-- Tracking with a shift. The point q follows the
forward orbit of the translate of p with initial bound R. -/
def Tracks (p q : M) (σ a R : ℝ) : Prop :=
  ∀ b : ℝ, 0 ≤ b → dist (A.act b q) (A.act (b+σ) p) ≤ R * exp (-a*b)

/-- Difference along shifted orbits. Retain the shift even
when the initial orbit is periodic. -/
def weakGap (φ : M → ℝ) (p q : M) (σ b : ℝ) : ℝ :=
  φ (A.act b q) - φ (A.act (b+σ) p)

/-- Forward weight. Correct the integral by the cost of
the initial translation. -/
def omegaPlus (φ : M → ℝ) (P : ℝ) (p q : M) (σ : ℝ) : ℝ :=
  (∫ b in Ioi 0, A.weakGap φ p q σ b) - A.logCost φ P σ p

/-- Backward weight. Reverse both time and shift. -/
def omegaMinus (φ : M → ℝ) (P : ℝ) (p q : M) (σ : ℝ) : ℝ :=
  A.backward.omegaPlus φ P p q (-σ)

/-- Time reversal. Reverse the signed integration interval. -/
theorem logCost_backward (φ : M → ℝ) (P t : ℝ) (p : M) :
    A.backward.logCost φ P t p = -Visits.total A φ (-t) p - t*P := by
  unfold logCost Visits.total
  simp_rw [backward_act]
  rw [intervalIntegral.integral_comp_neg (f := fun b => φ (A.act b p)), neg_zero,
    intervalIntegral.integral_symm]

/-- Finite cost difference. Split off a signed interval of
length σ at the initial point. -/
theorem cost_difference (hφ : Continuous φ) (P : ℝ) (p q : M) (σ t : ℝ) :
    A.logCost φ P (t-σ) q - A.logCost φ P t p =
      (∫ b in (0:ℝ)..t-σ, A.weakGap φ p q σ b) - A.logCost φ P σ p := by
  have hc (x : M) : Continuous (fun b => φ (A.act b x)) :=
    hφ.comp (A.joint.comp (continuous_id.prodMk continuous_const))
  have he := Visits.total_add A hφ σ (t-σ) p
  rw [add_sub_cancel] at he
  unfold logCost
  rw [he]
  unfold weakGap Visits.total
  simp_rw [← A.add]
  rw [intervalIntegral.integral_sub ((hc q).intervalIntegrable _ _)
    ((hc (A.act σ p)).intervalIntegrable _ _)]
  ring

/-- Forward and backward orbital weights. The two shifted
orbits agree at every integration time. -/
theorem omega_flow (φ : M → ℝ) (P : ℝ) (p : M) (t : ℝ) :
    A.omegaPlus φ P p (A.act t p) t = t*P - Visits.total A φ t p ∧
    A.omegaMinus φ P p (A.act t p) t = -(t*P - Visits.total A φ t p) := by
  simp [omegaMinus, omegaPlus, weakGap, logCost_backward, A.add]
  unfold logCost
  constructor <;> ring_nf
  simp

variable {A}

/-- Exponential majorant. Hölder variation multiplies the
exponential rate by the Hölder exponent. -/
theorem Tracks.gap_bound (h : A.Tracks p q σ a R) (hφ : HolderControl φ α K)
    (hα : 0 < α) (hR : 0 ≤ R) {b : ℝ} (hb : 0 ≤ b) :
    |A.weakGap φ p q σ b| ≤ K * R^α * exp (-(a*α)*b) := by
  unfold weakGap
  rw [← Real.norm_eq_abs]
  refine (hφ.variation _ _).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg (h b hb) hα.le) hφ.nonneg).trans_eq ?_)
  rw [Real.mul_rpow hR (exp_pos _).le, ← Real.exp_mul, ← mul_assoc]
  congr 2
  ring

/-- Absolute integrability. Integrate the exponential
majorant on the positive half-line. -/
theorem Tracks.integrable (h : A.Tracks p q σ a R) (hφ : HolderControl φ α K)
    (hα : 0 < α) (ha : 0 < a) (hR : 0 ≤ R) :
    IntegrableOn (A.weakGap φ p q σ) (Ioi 0) := by
  have hc : Continuous (A.weakGap φ p q σ) :=
    ((hφ.continuous hα).comp (A.joint.comp (continuous_id.prodMk continuous_const))).sub
      ((hφ.continuous hα).comp
        (A.joint.comp ((continuous_id.add continuous_const).prodMk continuous_const)))
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (mul_pos ha hα)) 0).const_mul
    (K*R^α)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
  rw [Real.norm_eq_abs]
  exact h.gap_bound hφ hα hR (le_of_lt hb)

end Flows.Anosov.Flow

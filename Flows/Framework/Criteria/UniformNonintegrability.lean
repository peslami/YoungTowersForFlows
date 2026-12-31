module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Inverse branches and the differentiated roof series -/

@[expose] public section
open Set Filter Topology
namespace Flows.Framework
noncomputable section

/-- For Remark 4.4. Interval branches. The function R is the
stable roof composed with a single inverse branch. Derivatives
are taken within the interval, including any endpoints. -/
structure IntervalBranches (ι : Type*) where
  I : Set ℝ
  convex : Convex ℝ I
  unit : ∀ x ∈ I, ∀ z ∈ I, |x-z| ≤ 1
  h : ι → ℝ → ℝ
  R : ι → ℝ → ℝ
  dh : ι → ℝ → ℝ
  dR : ι → ℝ → ℝ
  maps : ∀ i, MapsTo (h i) I I
  branch : ∀ i x, x ∈ I → HasDerivWithinAt (h i) (dh i x) I x
  roof : ∀ i x, x ∈ I → HasDerivWithinAt (R i) (dR i x) I x
  branch_cont : ∀ i, ContinuousOn (dh i) I
  roof_cont : ∀ i, ContinuousOn (dR i) I
  lam : ℝ
  K : ℝ
  positive : 0 < lam
  strict : lam < 1
  bound : 0 ≤ K
  contracts : ∀ i x, x ∈ I → |dh i x| ≤ lam
  regular : ∀ i x, x ∈ I → |dR i x| ≤ K

namespace IntervalBranches
variable {ι : Type*} (D : IntervalBranches ι) (a : ℕ → ι)

/-- Successive inverse images. The symbol
numbered zero acts first. -/
def point : ℕ → ℝ → ℝ
  | 0 => id
  | n+1 => D.h (a n) ∘ point n

/-- Derivative of an inverse composition.
The factors are evaluated at the successive images. -/
def speed : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x => D.dh (a n) (D.point a n x) * speed n x

/-- Range of the inverse composition. -/
theorem point_maps (n : ℕ) : MapsTo (D.point a n) D.I D.I := by
  induction n with
  | zero => exact mapsTo_id D.I
  | succ n ih => exact (D.maps _).comp ih

/-- Chain rule on the interval. -/
theorem point_deriv (n : ℕ) (x : ℝ) (hx : x ∈ D.I) :
    HasDerivWithinAt (D.point a n) (D.speed a n x) D.I x := by
  induction n with
  | zero => exact (hasDerivAt_id x).hasDerivWithinAt
  | succ n ih => exact (D.branch _ _ (D.point_maps a n hx)).comp x ih (D.point_maps a n)

/-- Continuous derivative of an inverse composition. -/
theorem speed_cont (n : ℕ) : ContinuousOn (D.speed a n) D.I := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    exact ((D.branch_cont _).comp (fun x hx => (D.point_deriv a n x hx).continuousWithinAt)
      (D.point_maps a n)).mul ih

/-- Geometric derivative bound. -/
theorem speed_bound (n : ℕ) (x : ℝ) (hx : x ∈ D.I) : |D.speed a n x| ≤ D.lam^n := by
  induction n with
  | zero => simp [speed]
  | succ n ih =>
    rw [speed,abs_mul,pow_succ']
    exact mul_le_mul (D.contracts _ _ (D.point_maps a n hx)) ih (abs_nonneg _) D.positive.le

/-- Centered roof increment. The center z is
the same for all pasts and all terms. -/
def term (z : ℝ) (n : ℕ) (x : ℝ) :=
  D.R (a n) (D.point a n x) - D.R (a n) (D.point a n z)

/-- Differentiated increment. The centering
term has zero derivative. -/
def slope (n : ℕ) (x : ℝ) := D.dR (a n) (D.point a n x) * D.speed a n x

/-- Derivative of one increment. -/
theorem term_deriv (z : ℝ) (n : ℕ) (x : ℝ) (hx : x ∈ D.I) :
    HasDerivWithinAt (D.term a z n) (D.slope a n x) D.I x :=
  ((D.roof _ _ (D.point_maps a n hx)).comp x
    (D.point_deriv a n x hx) (D.point_maps a n)).sub_const _

/-- Uniform bound on a differentiated increment. -/
theorem slope_bound (n : ℕ) (x : ℝ) (hx : x ∈ D.I) :
    ‖D.slope a n x‖ ≤ D.K * D.lam^n := by
  rw [Real.norm_eq_abs,slope,abs_mul]
  exact mul_le_mul (D.regular _ _ (D.point_maps a n hx)) (D.speed_bound a n x hx)
    (abs_nonneg _) D.bound

/-- Uniform bound on a centered increment. -/
theorem term_bound {z : ℝ} (hz : z ∈ D.I) (n : ℕ) (x : ℝ) (hx : x ∈ D.I) :
    ‖D.term a z n x‖ ≤ D.K * D.lam^n * |x-z| := by
  have h := D.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (D.term_deriv a z n) (D.slope_bound a n) hz hx
  simpa only [term,sub_self,sub_zero,Real.norm_eq_abs] using h

end IntervalBranches
end
end Flows.Framework

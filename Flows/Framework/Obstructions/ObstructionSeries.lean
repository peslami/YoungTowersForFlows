module

public import Flows.Framework.Obstructions.ObstructionCentered
public import Flows.Framework.Criteria.WordComparison

/-! # The series of centered transfers -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    {f : X → ℂ} {D L H : ℝ}

variable (x₀ : X) (u : ι → ℂ)

/-- Centered renewal series.
Retain the input at index zero. All higher terms vanish
at the reference point. -/
def series (f : X → ℂ) (x : X) :=
  ∑' n : ℕ, (centered T x₀ u)^[n] f x

/-- Constant discarded in renewal.
Evaluate the uncentered transfer of the series at the fixed point. -/
def scalar (f : X → ℂ) := transfer T u (series T x₀ u f) x₀

/-- Denominator.
The missing constant is recovered by a scalar equation. -/
def denominator := 1 - scalar T x₀ u (fun _ => 1)

variable {T u}

/-- Bounds on the iterates.
Every iterate satisfies all three bounds at the same scale. -/
theorem Control.iterate (h : Control T f D) (ht : Long T) (hu : Close T u) (n : ℕ) :
    Control T ((centered T x₀ u)^[n] f) (factor T ^ n * D) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [iterate_succ_apply',pow_succ',mul_assoc]
    exact ih.step ht hu x₀

/-- Absolute convergence.
The geometric majorant does not depend on the evaluation point. -/
theorem Control.summable (h : Control T f D) (ht : Long T) (hu : Close T u) (x : X) :
    Summable (fun n : ℕ => (centered T x₀ u)^[n] f x) := by
  have hr := factor_range T
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by linarith [hr.1] : 0 ≤ factor T) hr.2).mul_right D)
    fun n => (h.iterate x₀ ht hu n).bound x

/-- Absolute size of the perturbed coefficients.
Add the unit coefficient to the summable perturbation. -/
theorem Close.size (hu : Close T u) : Size T u 2 := by
  intro x
  obtain ⟨s,hs,he⟩ := hu x
  have hi (i : ι) : ‖u i‖ * T.q i x ≤ ‖u i - 1‖ * T.q i x + T.q i x := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using norm_le_norm_sub_add (u i) 1)
      (T.strips.positive i x).le
  have hm := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (norm_nonneg _) (T.strips.positive i x).le) hi
    (he.add (weights T x)).summable
  refine ⟨_,(hm.tsum_le_tsum hi (he.add (weights T x)).summable).trans
    ((he.add (weights T x)).tsum_eq.le.trans ?_),hm.hasSum⟩
  linarith [Real.exp_le_one_iff.mpr (show -T.C ≤ 0 by linarith [T.constant])]

/-- Uniform bound on the series.
The same bound applies to every truncated series. -/
theorem Control.bound_series (h : Control T f D) (ht : Long T) (hu : Close T u) (x : X) :
    ‖series T x₀ u f x‖ ≤ (1-factor T)⁻¹ * D := by
  have hr := factor_range T
  have hm := (hasSum_geometric_of_lt_one (by linarith [hr.1] : 0 ≤ factor T) hr.2).mul_right D
  have hs := (h.summable x₀ ht hu x).norm
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (fun n => (h.iterate x₀ ht hu n).bound x) hm.summable).trans_eq hm.tsum_eq)

end
end Flows.Framework.YoungStructure.Obstruction

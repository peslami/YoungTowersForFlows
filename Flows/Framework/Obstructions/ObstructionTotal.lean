module

public import Flows.Framework.Obstructions.ObstructionReassemble
public import Flows.Framework.Obstructions.ObstructionContradiction
public import Flows.Framework.Obstructions.ObstructionResidues

/-! # The analytic identity near returning frequencies -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    (x₀ : X) (y₀ : Y)


variable {b : Option ℕ → ℝ} {z : ℂ} {n : Option ℕ} {f g : X → ℂ} {D G : ℝ}

variable {a r : ℝ}

variable {k : ℕ}

/-- Integrability up to a complete block.
Partial sums of the roof are increasing on one common
full set of initial futures. -/
theorem residual_moment {j : ℕ} (hj : j ≤ k) (ha : 0 < a)
    (hi : Integrable (fun x => Real.exp (a*elapsed T.F T.B.timeS k x)) T.ν) :
    Integrable (fun x => Real.exp (a*elapsed T.F T.B.timeS j x)) T.ν := by
  refine hi.mono' (measurable_const.mul (measurable_elapsed
    T.strips.invariant.measurable T.timeS j)).exp.aestronglyMeasurable ?_
  have he := ae_all_iff.mpr fun m : ℕ =>
    (T.strips.invariant.iterate m).quasiMeasurePreserving.ae T.lower_ae
  filter_upwards [he] with x hx
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ha.le
  rw [elapsed_eq,elapsed_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
    fun i _ _ => T.positive.le.trans (hx i)

/-- Regularity of the total numerator.
The number of terms is fixed before the return sequence. -/
theorem total_regular (hk : 0 < k) (h : ∀ x z y v, displacement T.B.shift x z y v = 0)
    (hb : Returns (duration T x₀ y₀) b) (ha : 0 < a) (hr : r ≤ a) (hr' : r ≤ 1)
    (hi : Integrable (fun x => Real.exp (a*elapsed T.F T.B.timeS k x)) T.ν)
    (ht : Long (T.iterate hk))
    (hu : ∀ n z, z ∈ Metric.ball (0 : ℂ) r →
      Close (T.iterate hk) (wave (duration (T.iterate hk) x₀ y₀) b n z))
    (hf : Family (T.iterate hk) (Metric.ball (0 : ℂ) r)
      (wave (duration (T.iterate hk) x₀ y₀) b)) :
    Regular (Metric.ball 0 r) (total T x₀ y₀ hk b) := by
  have he (j : ℕ) (hj : j ∈ Finset.range k) :=
    residual_regular T x₀ y₀ hk h hb j ha hr hr'
      (residual_moment T (Finset.mem_range.mp hj).le ha hi) ht hu hf
  exact ⟨fun n => DifferentiableOn.fun_sum fun j hj => (he j hj).diff n,
    fun z hz => tendsto_finsetSum _ fun j hj => (he j hj).joint z hz⟩

/-- Nonzero total numerator at the origin.
Each residual contribution supplies one unit. -/
theorem total_origin (hk : 0 < k) (hb : b none = 0) :
    total T x₀ y₀ hk b none 0 ≠ 0 := by
  simp [total,residual_origin T x₀ y₀ hk hb,hk.ne']

end
end Flows.Framework.YoungStructure.Obstruction

module

public import Flows.Framework.Obstructions.ObstructionRenewal
public import Flows.Framework.Criteria.WordComparison

/-! # Renewal in the region of absolute convergence -/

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

variable {T u} {r : ℝ}

/-- Uniform modulus bound.
On the open right half-plane the lower bound on the
strip times gives a strict contraction in supremum norm. -/
theorem size_of_norm (T : YoungStructure ψ X Y ι) (hu : ∀ i, ‖u i‖ ≤ r) :
    Size T u r := by
  intro x
  have hh := (weights T x).mul_left r
  have hb (i : ι) := mul_le_mul_of_nonneg_right (hu i) (T.strips.positive i x).le
  have hs := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (norm_nonneg _) (T.strips.positive i x).le) hb hh.summable
  exact ⟨_,(hs.tsum_le_tsum hb hh.summable).trans_eq (hh.tsum_eq.trans (mul_one _)),hs.hasSum⟩

/-- No bounded fixed vector.
Iterate the supremum bound at every point. -/
theorem Size.unique (h : Size T u r) (hr : 0 ≤ r) (hr' : r < 1)
    (hf : ∀ x, ‖f x‖ ≤ D) (he : ∀ x, f x = transfer T u f x) (x : X) :
    f x = 0 := by
  have hb (n : ℕ) (y : X) : ‖f y‖ ≤ r^n*D := by
    induction n generalizing y with
    | zero => simpa using hf y
    | succ n ih =>
      rw [he y,pow_succ',mul_assoc]
      exact (h.bound ih y).2
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const D
  rw [zero_mul] at hz
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hz
    (Eventually.of_forall fun n => hb n x))

/-- Nonvanishing on the right.
At a zero the centered series on the unit input would
be a fixed vector taking value one at the anchor. -/
theorem nonzero (ht : Long T) (hu : Close T u) (hs : Size T u r)
    (hr : 0 ≤ r) (hr' : r < 1) : denominator T x₀ u ≠ 0 := by
  intro he
  have hc := unit_control T
  have hw (x : X) := hc.renew x₀ ht hu x
  have hv := hs.unique hr hr' (hc.bound_series x₀ ht hu) (fun x => sub_eq_zero.mp
    ((hw x).trans he)) x₀
  have he' := hw x₀
  unfold scalar at he'
  rw [hv] at he'
  exact one_ne_zero (α := ℂ) (by linear_combination -he')

/-- Bounded numerator.
The bound can depend on the chosen multiplier. -/
theorem Control.numerator_bound (h : Control T f D) (ht : Long T) (hu : Close T u) :
    ∃ K : ℝ, ∀ x, ‖numerator T x₀ u f x‖ ≤ K := by
  refine ⟨‖denominator T x₀ u‖*((1-factor T)⁻¹*D) +
    ‖scalar T x₀ u f‖*((1-factor T)⁻¹*1),fun x => ?_⟩
  unfold numerator
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.bound_series x₀ ht hu x) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ((unit_control T).bound_series x₀ ht hu x) (norm_nonneg _))

end
end Flows.Framework.YoungStructure.Obstruction

module

public import Flows.Framework.InvariantDensity.LogRegular

/-! # Convergence and distortion of the transfer sum

The mass of each strip controls its weight everywhere. This gives
an absolutely convergent series and a common summable bound for
the transfer of uniformly bounded functions.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
open Topology
variable [MeasurableSpace X] {B : BranchData X Y ι} {q : ι → X → ℝ}
    {F : X → X} {A : ι → Set X} {μ : Measure X}
variable [MetricSpace X] {lam ζ C D : ℝ} {f : X → ℝ}
variable (g : ReferenceLaw B q F A μ) (d : Past.Distortion B q lam ζ C)

namespace ReferenceLaw
include g d

/-- Uniform weight estimate. Compare each branch
weight to its own integral. -/
theorem weight_bound (i : ι) (x : X) : q i x ≤ Real.exp C * μ.real (A i) := by
  have h : LogRegular (q i) ζ C := ⟨d.positive i,d.logs i⟩
  have he := h.upper d.diameter d.exponent d.constant g.mass x
  have hn := ne_top_of_le_ne_top (g.mass.trans_ne ENNReal.one_ne_top)
    (measure_mono (subset_univ (A i)))
  rw [g.strip_mass,← ENNReal.ofReal_toReal hn,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)] at he
  exact he

variable [Countable ι]

/-- Summable majorant. At each point the sum of
branch weights is finite before normalization. -/
theorem summable_weights (x : X) : Summable (fun i => q i x) :=
  Summable.of_nonneg_of_le (fun i => (d.positive i x).le) (fun i => g.weight_bound d i x)
    (g.summable_mass.mul_left (Real.exp C))

/-- Transfer series. The bound on the function
is independent of the branch. -/
theorem summable_transfer {L : ℝ} (hp : ∀ x, 0 < f x) (hb : ∀ x, f x ≤ L) (x : X) :
    Summable (fun i => q i x * f (B.inverse i x)) :=
  Summable.of_nonneg_of_le (fun i => (mul_pos (d.positive i x) (hp _)).le)
    (fun i => mul_le_mul_of_nonneg_left (hb _) (d.positive i x).le)
    ((g.summable_weights d x).mul_right L)

/-- Preservation of the integral. Absolute convergence
identifies the real sum with the nonnegative extended integral. -/
theorem transfer_mass {L : ℝ} (hm : Measurable f) (hp : ∀ x, 0 < f x)
    (hb : ∀ x, f x ≤ L) :
    (∫⁻ x, ENNReal.ofReal (transfer B q f x) ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  refine Eq.trans (lintegral_congr ?_) (g.sum_integral _ hm.ennreal_ofReal)
  intro x
  rw [transfer,ENNReal.ofReal_tsum_of_nonneg
    (fun i => (mul_pos (d.positive i x) (hp _)).le) (g.summable_transfer d hp hb x)]
  simp_rw [ENNReal.ofReal_mul (d.positive _ _).le]

end ReferenceLaw

omit [MeasurableSpace X] in
/-- Single weighted branch. Contraction of the
inverse branch compensates for the additional logarithmic variation
of the weight. -/
theorem Past.Distortion.weighted (d : Distortion B q lam ζ C)
    (h : LogRegular f ζ (distortionBound lam ζ C)) (i : ι) :
    LogRegular (fun x => q i x * f (B.inverse i x)) ζ (distortionBound lam ζ C) := by
  refine ⟨fun x => mul_pos (d.positive i x) (h.pos _),fun x y => ?_⟩
  rw [Real.log_mul (d.positive i _).ne' (h.pos _).ne',
    Real.log_mul (d.positive i _).ne' (h.pos _).ne',add_sub_add_comm]
  have hb := (h.logs (B.inverse i x) (B.inverse i y)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg (d.contracts i x y) d.exponent.le) d.geometric.1)
  rw [Real.mul_rpow d.factor.le dist_nonneg] at hb
  refine (abs_add_le _ _).trans ((add_le_add (d.logs i x y) hb).trans_eq ?_)
  rw [← mul_assoc,← add_mul,d.geometric.2]

end Flows.Framework

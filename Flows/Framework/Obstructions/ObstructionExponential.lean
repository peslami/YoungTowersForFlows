module

public import Flows.Framework.Obstructions.ObstructionAnalytic
public import Flows.Framework.Obstructions.ObstructionRoof
public import Flows.Framework.Towers.YoungIterate

/-! # Exponential integrability of the strip times -/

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

variable {a : ℝ}

/-- Exponential series at each future.
Use the first conditional moment and the normalization
of the residual past. -/
theorem exponential (ha : 0 < a) (hi : Integrable (fun x => Real.exp (a*T.B.timeS x)) T.ν)
    (x : X) :
    Summable fun i => T.q i x * Real.exp (a*T.B.timeS (T.B.inverse i x)) := by
  obtain ⟨V⟩ := T.realize
  obtain ⟨D,_,hD⟩ := V.moment_uniform ha hi
  have he := (hD x).trans_lt ENNReal.ofReal_lt_top
  rw [V.moment_succ] at he
  have hz (z : X) : V.moment a 0 z = 1 := by
    simp [Realization.moment,Realization.preceding,elapsed,V.E.normalized]
  simp_rw [hz,mul_one] at he
  apply (ENNReal.summable_toReal he.ne).congr
  intro i
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (T.strips.positive i x).le,mul_comm]

/-- Exponential series for the cohomologous clock.
Changing origins costs only the exponential of twice the
uniform bound on the shift. -/
theorem duration_exp (h : ∀ x z y v, displacement T.B.shift x z y v = 0)
    (ha : 0 < a) (hi : Integrable (fun x => Real.exp (a*T.B.timeS x)) T.ν) (x : X) :
    Summable fun i => T.q i x * Real.exp (a*duration T x₀ y₀ i) := by
  obtain ⟨K,hK⟩ := T.bounded
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (T.strips.positive _ _).le
    (Real.exp_pos _).le) ?_ ((exponential T ha hi x).mul_right (Real.exp (a*(2*K))))
  intro i
  rw [mul_assoc,← Real.exp_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (T.strips.positive _ _).le
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ha.le
  rw [roof T x₀ y₀ h i _ (T.strips.inside _ _),T.strips.right]
  unfold correction
  linarith [(abs_le.mp (hK x y₀)).1,(abs_le.mp (hK (T.B.inverse i x) y₀)).2]

/-- Choice of block length.
The distortion constant for iterates is independent of the
length while the branch contraction tends to zero. -/
theorem long_blocks : ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k, Long (T.iterate hk) := by
  let A := 8 * max T.C (distortionBound T.lam T.ζ T.C)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one T.distortion.factor.le T.distortion.strict
  have he := (ht.rpow_const (p := T.ζ) (.inr T.distortion.exponent.le)).const_mul A
  rw [Real.zero_rpow T.distortion.exponent.ne',mul_zero] at he
  filter_upwards [eventually_gt_atTop 0,he.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/2 by norm_num))] with k hk hc
  exact ⟨hk,hc.le⟩

end
end Flows.Framework.YoungStructure.Obstruction

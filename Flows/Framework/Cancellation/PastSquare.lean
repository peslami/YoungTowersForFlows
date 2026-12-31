module

public import Flows.Framework.Cancellation.ShortClocks
public import Flows.Framework.Cancellation.ShortLine

/-! # Comparing preceding times at a common past marginal -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section

/-- Integral over the past marginal.
Fix the future and include the joint density in the integrand
so that two futures can be compared at the same past. -/
theorem conditional_formula (x : X) (f : (ℕ → ι) → ℝ) :
    (∫ y, f y ∂V.E.K x) = ∫ y, V.E.H x y * f y ∂V.E.m.snd := by
  have hm : Measurable fun y => ENNReal.ofReal (V.E.H x y) :=
    (V.E.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  obtain ⟨D,hD,hd⟩ := V.E.bounds
  have hp (y) : 0 ≤ V.E.H x y := (inv_pos.mpr hD).le.trans (hd x y).1
  rw [V.E.conditional,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]

/-- Domination of the past marginal.
The uniform lower bound for the joint density controls the
past marginal by the conditional measure at every future. -/
theorem past_domination :
    ∃ K : ℝ, 0 < K ∧ ∀ x, V.E.m.snd ≤ ENNReal.ofReal K • V.E.K x := by
  obtain ⟨K,hK,h⟩ := V.E.bounds
  refine ⟨K,hK,fun x => ?_⟩
  have hm : Measurable fun y => ENNReal.ofReal (V.E.H x y) :=
    (V.E.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [V.E.conditional,← withDensity_smul _ hm]
  refine le_trans withDensity_one.symm.le (withDensity_mono ?_)
  refine Eventually.of_forall fun y => ?_
  simpa only [Pi.one_apply,Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul hK.le,mul_comm K] using
    ENNReal.one_le_ofReal.mpr ((inv_le_iff_one_le_mul₀ hK).mp (h x y).1)

/-- Squared cost on the past marginal.
Taking the square root of the domination constant transfers
the conditional estimate without changing the exponential rate. -/
theorem preceding_past_square :
    ∃ J : ℝ, 0 < J ∧ ∀ {a L : ℝ} {n : ℕ} {x : X},
      V.moment (2*a) n x ≤ ENNReal.ofReal (Real.exp (L*(2*a)*n)) → ∀ D : ℝ,
      let B := fun y => Real.exp (a * preceding (T := T) n (x,y)) * D
      Measurable B ∧ Integrable (fun y => B y ^ 2) V.E.m.snd ∧
        (∫ y, B y ^ 2 ∂V.E.m.snd) ≤ (J * (Real.exp (L*a*n)*D))^2 := by
  obtain ⟨K,hK,h⟩ := V.past_domination
  refine ⟨Real.sqrt K,Real.sqrt_pos.2 hK,?_⟩
  intro a L n x hm D B
  obtain ⟨hb,hi,hu⟩ := V.preceding_square hm D
  have hj := hi.smul_measure (ENNReal.ofReal_ne_top (r := K))
  refine ⟨hb,hj.mono_measure (h x),?_⟩
  have hk := integral_mono_measure (h x) (Eventually.of_forall fun _ => sq_nonneg _) hj
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hK.le] at hk
  rw [mul_pow,Real.sq_sqrt hK.le]
  exact hk.trans (mul_le_mul_of_nonneg_left hu hK.le)

end
end Flows.Framework.YoungStructure.Realization

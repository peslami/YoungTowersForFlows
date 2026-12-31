module

public import Flows.Framework.Profiles.PastStep

/-! # A uniform conditional exponential moment -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)
open scoped ENNReal
noncomputable section

/-- Uniform one-step bound.
Compare the stable roof with the preceding unstable time and
use the upper density bound for each fixed future. -/
theorem moment_uniform {c : ℝ} (hc : 0 < c)
    (h : Integrable (fun x => Real.exp (c * T.B.timeS x)) T.ν) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, V.moment c 1 x ≤ ENNReal.ofReal D := by
  obtain ⟨K,hK⟩ := T.bounded
  obtain ⟨L,hL,hl⟩ := V.E.bounds
  let f (y : ℕ → ι) := ENNReal.ofReal (Real.exp (c * V.previousTime y))
  let B := ENNReal.ofReal L * ENNReal.ofReal (Real.exp (c * (2*K)))
  have hb : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have ht : (∫⁻ y, f y ∂V.E.m.snd) < ⊤ := (V.previous_integrable hc h).lintegral_lt_top
  refine ⟨(B * ∫⁻ y, f y ∂V.E.m.snd).toReal, ENNReal.toReal_nonneg, fun x => ?_⟩
  have hm : Measurable (fun y => V.E.H x y) :=
    V.E.measurable.comp (measurable_const.prodMk measurable_id)
  have hg : Measurable (fun y => ENNReal.ofReal (Real.exp
      (c * preceding (T := T) 1 (x,y)))) :=
    (measurable_const.mul ((measurable_preceding 1).comp
      (measurable_const.prodMk measurable_id))).exp.ennreal_ofReal
  rw [moment,V.E.conditional,lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hg,
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top hb ht.ne), ← lintegral_const_mul' B f hb]
  apply lintegral_mono_ae
  filter_upwards [V.full] with y hy
  unfold B f
  rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hl x y).2) ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have e := V.preceding_eq 1 (x,y) hy
  rw [elapsed,elapsed,add_zero,iterate_one] at e
  linarith [(abs_le.mp (hK x (V.π y))).2,
    (abs_le.mp (hK (backward T.B (x,y)).1 (V.π (backward T.B (x,y)).2))).1]

/-- Exponential chord. Convexity between zero
and the fixed exponent gives linear dependence on the smaller exponent. -/
theorem exp_chord {a c : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hac : a ≤ c) (t : ℝ) :
    ENNReal.ofReal (Real.exp (a*t)) ≤
      1 + ENNReal.ofReal (a/c) * ENNReal.ofReal (Real.exp (c*t)) := by
  have hd := div_nonneg ha hc.le
  have he := convexOn_exp.2 (mem_univ (c*t)) (mem_univ 0)
    hd (sub_nonneg.mpr ((div_le_one hc).2 hac)) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one,
    ← mul_assoc,div_mul_cancel₀ _ hc.ne'] at he
  rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Stable moment bound. Use the same constants
for all lengths, futures and exponents in the closed interval. -/
theorem stable_moments (ht : T.ExponentialTail) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ a : ℝ, 0 ≤ a → a ≤ c → ∀ n : ℕ, ∀ x,
      V.moment a n x ≤ ENNReal.ofReal (Real.exp (C*a*n)) := by
  obtain ⟨c,hc,h⟩ := ht
  obtain ⟨D,hD,hd⟩ := V.moment_uniform hc h
  refine ⟨c,D/c,hc,by positivity,fun a ha hac n x => ?_⟩
  rw [mul_comm _ (n : ℝ), Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
  refine V.moment_pow (fun z => ?_) n x
  unfold moment
  refine le_trans (lintegral_mono fun y => exp_chord hc ha hac
    (preceding (T := T) 1 (z,y))) ?_
  rw [lintegral_add_left measurable_const,lintegral_const,V.E.normalized,mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (add_le_add le_rfl (mul_le_mul_right (hd z) _)) ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ a/c), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  convert Real.add_one_le_exp (D / c * a) using 1
  ring

end
end Realization
end YoungStructure
end Flows.Framework

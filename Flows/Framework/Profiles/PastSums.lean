module

public import Flows.Framework.Profiles.PastUniform

/-! # Exponential moments of the two preceding return sums -/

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

/-- Joint stable moment.
Integrate the conditional estimate over the normalized future measure. -/
theorem joint_moment {a : ℝ} {n : ℕ} {D : ℝ≥0∞} (h : ∀ x, V.moment a n x ≤ D) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (a * preceding (T := T) n p)) ∂V.E.m) ≤ D := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  let _ : ProbabilityTheory.IsMarkovKernel V.E.K := ⟨fun x => ⟨V.E.normalized x⟩⟩
  have hm : Measurable (fun p => ENNReal.ofReal (Real.exp (a * preceding (T := T) n p))) :=
    (measurable_const.mul (measurable_preceding n)).exp.ennreal_ofReal
  rw [V.E.disintegration, Measure.lintegral_compProd hm]
  exact (lintegral_mono (g := fun _ => D) h).trans (by rw [lintegral_const,T.mass,mul_one])

/-- Unstable sums.
The two endpoint shifts cost one fixed factor for all lengths.
The marginal on pasts is taken after comparing the two clocks. -/
theorem unstable_moments (ht : T.ExponentialTail) :
    ∃ c C D : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < D ∧ ∀ a : ℝ, 0 ≤ a → a ≤ c → ∀ n : ℕ,
      (∫⁻ y, ENNReal.ofReal (Real.exp (a * elapsed tail V.previousTime n y)) ∂V.E.m.snd)
        ≤ ENNReal.ofReal (D * Real.exp (C*a*n)) := by
  obtain ⟨c,C,hc,hC,h⟩ := V.stable_moments ht
  obtain ⟨K,hK⟩ := T.bounded
  refine ⟨c,C,Real.exp (c * (2*|K|)),hc,hC,Real.exp_pos _,fun a ha hac n => ?_⟩
  have hm : Measurable (fun y => ENNReal.ofReal
      (Real.exp (a * elapsed tail V.previousTime n y))) :=
    (measurable_const.mul (measurable_elapsed measurable_tail
      V.measurable_previousTime n)).exp.ennreal_ofReal
  rw [Measure.snd,lintegral_map hm measurable_snd,ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_right (V.joint_moment (h a ha hac n)) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  have hs : MeasurePreserving Prod.snd V.E.m V.E.m.snd := ⟨measurable_snd,rfl⟩
  filter_upwards [hs.quasiMeasurePreserving.ae V.full] with p hp
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hac
    (by positivity : 0 ≤ 2*|K|)) le_rfl)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ ha
  let q := (backward T.B)^[n] p
  rw [V.preceding_eq n p hp]
  linarith [(abs_le.mp (hK p.1 (V.π p.2))).1,
    (abs_le.mp (hK q.1 (V.π q.2))).2, le_abs_self K]

end
end Realization
end YoungStructure
end Flows.Framework

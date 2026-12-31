module

public import Flows.Framework.Plaques.UnstableFibers

/-! # The unstable integral formula for phase observables -/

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
local notation "Z" => (X × (ℕ → ι)) × ℝ
open NaturalExtension

/-- Joint density. Integrate first over futures
against the original base measure, then over the past marginal. -/
theorem integrate_joint {h : X × (ℕ → ι) → ℝ} (hh : Integrable h V.E.m) :
    (∫ p, h p ∂V.E.m) = ∫ y, ∫ x, V.E.H x y * h (x,y) ∂T.ν ∂V.E.m.snd := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  have hm : Measurable fun p : X × (ℕ → ι) => ENNReal.ofReal (V.E.H p.1 p.2) :=
    V.E.measurable.ennreal_ofReal
  have hf : ∀ᵐ p ∂T.ν.prod V.E.m.snd, ENNReal.ofReal (V.E.H p.1 p.2) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi := hh
  rw [V.E.joint] at hi
  have hj := (integrable_withDensity_iff_integrable_smul' hm hf).mp hi
  conv_lhs => rw [V.E.joint,integral_withDensity_eq_integral_toReal_smul hm hf,
    integral_prod_symm _ hj]
  obtain ⟨L,hL,hl⟩ := V.E.bounds
  have hp (x y) : 0 ≤ V.E.H x y := (inv_pos.mpr hL).le.trans (hl x y).1
  simp only [ENNReal.toReal_ofReal (hp _ _),smul_eq_mul]

/-- Unstable integral formula.
The joint density multiplies the height integral before integration
against the two marginal measures. -/
theorem unstable_integral {k : M → ℝ} (hk : Integrable k V.phaseMeasure) :
    (∫ p, k p ∂V.phaseMeasure) =
      (∫ x, T.B.timeS x ∂T.ν)⁻¹ * ∫ y, ∫ x, V.E.H x y *
        (∫ v in Ico (-V.previousTime y) 0, k (ψ.act v (T.u (x,V.π y)))) ∂T.ν ∂V.E.m.snd := by
  obtain ⟨hi,he⟩ := V.integrate_height hk
  rw [he,V.integrate_joint hi]
  rfl

/-- Time translation of the second observable.
The observation time is added to the signed unstable height. -/
theorem unstable_correlation {f g : M → ℝ} {t : ℝ}
    (h : Integrable (fun p => f p * g (ψ.act t p)) V.phaseMeasure) :
    (∫ p, f p * g (ψ.act t p) ∂V.phaseMeasure) =
      (∫ x, T.B.timeS x ∂T.ν)⁻¹ * ∫ y, ∫ x, V.E.H x y *
        (∫ v in Ico (-V.previousTime y) 0, f (ψ.act v (T.u (x,V.π y))) *
          g (ψ.act (t+v) (T.u (x,V.π y)))) ∂T.ν ∂V.E.m.snd := by
  simpa only [ψ.add] using V.unstable_integral h

end
end Realization
end YoungStructure
end Flows.Framework

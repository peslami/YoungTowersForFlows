module

public import Flows.Framework.Plaques.LabelIntegral

/-! # Absolute bounds for delayed observations -/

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
variable {f : M → ℝ} {K α L A : ℝ}
local notation "B" => ℕ × (ℕ → ι)
variable {g : M → ℝ}

/-- Phase integrability.
Use boundedness of both functions and normalization in phase space. -/
theorem phase_product (h : V.UnstableRegular f K α) (hk : 0 < K)
    (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) (t : ℝ) :
    Integrable (fun p => f p * g (ψ.act t p)) V.phaseMeasure := by
  let _ : IsFiniteMeasure V.phaseMeasure :=
    ⟨by rw [V.phase_invariant.1]; exact ENNReal.one_lt_top⟩
  refine (integrable_const (K*|L|)).mono'
    (h.measurable.mul (hg.comp (V.phase_invariant.2 t).measurable)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (h.bound p) ((hb _).trans (le_abs_self L)) (abs_nonneg _) hk.le

/-- Integrability on labels. The height bound
applies even on exceptional pasts. No continuity of the test is needed. -/
theorem level_integrable (ht : T.ExponentialTail) (h : V.UnstableRegular f K α)
    (hk : 0 < K) (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) (t : ℝ) :
    Integrable ((V.levelFamily h hk).delayed ψ T.u T.ν t g) V.labels := by
  let _ := V.finite_labels ht
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  obtain ⟨D,hD,hd⟩ := V.E.bounds
  have hm := (V.levelFamily h hk).measurable_delayed ψ T.unstable_origin (ν := T.ν) t hg
  refine (integrable_const ((1+2*2)*(D*K)*|L|)).mono' hm.aestronglyMeasurable ?_
  refine Eventually.of_forall fun b => ?_
  rw [Real.norm_eq_abs]
  refine (((V.levelFamily h hk).profile b).observation_bound ψ T.unstable_origin T.mass
    (t-b.1) hg hb (mul_pos hD hk) (show (1:ℝ) ≤ 2 by norm_num)
    (V.level_support f b.1 b.2) (fun x => V.level_bound h b.1 b.2 x ?_)).2
  apply mul_le_mul_of_nonneg_right _ hk.le
  rw [abs_of_pos ((inv_pos.mpr hD).trans_le (hd x b.2).1)]
  exact (hd x b.2).2

/-- Inactive observation. Removing inactive
labels leaves every integrated observation unchanged. -/
theorem inactive_delayed (h : V.UnstableRegular f K α) (hk : 0 < K)
    (g : M → ℝ) (t : ℝ) (b : B) (hb : b ∉ V.active) :
    (V.levelFamily h hk).delayed ψ T.u T.ν t g b = 0 := by
  have he : V.previousTime b.2 ≤ b.1 := le_of_not_gt hb
  simp [ProfileFamily.delayed,Profile.observe,levelFamily,V.inactive_value f b.1 b.2 he]

end
end Realization
end YoungStructure
end Flows.Framework

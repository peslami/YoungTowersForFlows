module

public import Flows.Framework.Recovery.RecoveryTail
public import Flows.Framework.Profiles.HeightCut

/-! # Restriction to outer height shells -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}

/-- Cutoff dominated by the tail.
A multiplier of absolute value at most one supported outside
the central interval uses only the corresponding height tail. -/
theorem heightSize_shell (h : HeightBound f K) (hm : Measurable f)
    (hg : Measurable g) (hu : ∀ s, |g s| ≤ 1) (hs : ∀ s, |s| < b → g s = 0) :
    heightSize (fun s => g s * f s) ≤ heightTail b f := by
  let S := {s : ℝ | b ≤ |s|}
  have ht : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hi := (h.cut ht).2.1
  have he (s : ℝ) : (g s * f s)^2 ≤ (S.indicator f s)^2 := by
    by_cases hy : b ≤ |s|
    · rw [indicator_of_mem (show s ∈ S from hy),mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hu s))
    simp [hs s (lt_of_not_ge hy),sq_nonneg]
  have hj := HeightBound.majorize (hg.mul hm) hi he h.1 (h.cut ht).2.2
  exact Real.sqrt_le_sqrt (integral_mono hj.2.1 hi he)

end
end Flows.Framework

open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section

/-- Integrated outer pieces.
Use the same constants for every bounded cutoff outside the
central interval. The weighted bound may grow exponentially
with the initial scale. -/
theorem recovery_shell (ht : T.ExponentialTail) {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (q : ℝ), 0 ≤ q → ∀ (n : ℕ) (b : ℝ)
      (F : (ℕ → ι) → ℝ → ℝ) (g : ℝ → ℝ), Measurable (Function.uncurry F) →
      (∀ᵐ y ∂V.E.m.snd, WeightedHeight (F y) a (elapsed tail V.previousTime n y)
        (A*Real.exp (A*q))) →
      Measurable g → (∀ s, |g s| ≤ 1) → (∀ s, |s| < b → g s = 0) →
      let U := fun y => heightSize (fun s => g s * F y s)
      Integrable U V.E.m.snd ∧ (∫ y, U y ∂V.E.m.snd) ≤
        C * Real.exp (C*q+C*n-c*b) := by
  obtain ⟨c,L,D,hc,_,hL,hD,he⟩ := V.recovery_tail ht ha
  let C := A*D+A+L
  have hC : 0 < C := by unfold C; positivity
  refine ⟨c,C,hc,hC,fun q hq n b F g hm hw hg hu hs => ?_⟩
  obtain ⟨hi,hb⟩ := he n _ b F (by positivity) hm hw
  let U (y) := heightSize (fun s => g s * F y s)
  have hU : Measurable U := measurable_heightSize
    (F := fun y s => g s * F y s) ((hg.comp measurable_snd).mul hm)
  have hv : ∀ᵐ y ∂V.E.m.snd, U y ≤ heightTail b (F y) := by
    filter_upwards [hw] with y hy
    have hf : Measurable (F y) := hm.comp (measurable_const.prodMk measurable_id)
    exact heightSize_shell (hy.ordinary ha.le hf) hf hg hu hs
  have hj := hi.mono' hU.aestronglyMeasurable (hv.mono fun y hy => by
    rw [Real.norm_of_nonneg (show 0 ≤ U y from Real.sqrt_nonneg _)]; exact hy)
  refine ⟨hj,(integral_mono_ae hj hi hv).trans (hb.trans ?_)⟩
  rw [mul_right_comm A _ D,mul_assoc,← Real.exp_add]
  have h₁ : A ≤ C := by unfold C; nlinarith
  have h₂ : L ≤ C := by unfold C; nlinarith
  apply mul_le_mul (show A*D ≤ C by unfold C; linarith) _ (Real.exp_pos _).le hC.le
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right h₁ hq,
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) n)]

end
end Flows.Framework.YoungStructure.Realization

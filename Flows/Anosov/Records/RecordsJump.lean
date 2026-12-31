module

public import Flows.Anosov.Records.RecordsEarlier
public import Flows.Anosov.Records.RecordsRatio
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Integrating the scale ratio -/

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace Flows.Anosov.Records
variable {X : Type} {Q : Set X} {n k : ℕ} {x : X}
    {h : ℕ → X → ℝ} {cell : ℕ → X → Set X} {D : ℝ}

variable [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {τ : X → ℕ} {B c L C W d κ : ℝ} {w : X → ℝ}

/-- For Lemma 15.3. Jump integral.
Choose the power below the waiting decay threshold. -/
theorem jump_integral (hu : ν.real univ ≤ 1) (hb : 0 ≤ B)
    (ht : ∀ k : ℕ, ν.real {x | k < τ x} ≤ B * exp (-(c*k))) (hm : Measurable τ)
    (hk : 0 < κ) (hr : C*κ < c) (hl : 0 < L) (hW : 0 < W) (hd : 0 < d)
    (hq : MeasurableSet Q) (hw : Measurable w)
    (hs : ∀ x ∈ Q, L*exp (-(C*τ x))*W ≤ w x ∧ w x ≤ d) :
    IntegrableOn (fun x => (d/w x)^κ) Q ν ∧
    ν.real Q ≤ (∫ x in Q, (d/w x)^κ ∂ν) ∧
    (∫ x in Q, (d/w x)^κ ∂ν) ≤ ((L⁻¹)^κ * momentBound B c (C*κ)) * (d/W)^κ := by
  obtain ⟨hi,hi'⟩ := moment hu hb ht hm hr
  let R := (L⁻¹)^κ * (d/W)^κ
  have hp : 0 ≤ R := by unfold R; positivity
  have hh (x) (hx : x ∈ Q) : 0 < w x := lt_of_lt_of_le (by positivity) (hs x hx).1
  have hb' : ∀ᵐ x ∂ν.restrict Q, (d/w x)^κ ≤ R * exp (C*κ*τ x) := by
    filter_upwards [ae_restrict_mem hq] with x hx
    exact ratio_upper hW hd hl hk.le _ (hs x hx).1
  have hiq : IntegrableOn (fun x => (d/w x)^κ) Q ν := by
    have hf : Measurable (fun x => (d/w x)^κ) :=
      (Real.continuous_rpow_const hk.le).measurable.comp (measurable_const.div hw)
    apply (hi.const_mul R).integrableOn.mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hq,hb'] with x hx hx'
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hd.le (hh x hx).le) κ)]
    exact hx'
  refine ⟨hiq,?_,?_⟩
  · have ha : (∫ _ in Q, (1:ℝ) ∂ν) ≤ ∫ x in Q, (d/w x)^κ ∂ν := by
      apply integral_mono_ae (integrable_const _) hiq
      filter_upwards [ae_restrict_mem hq] with x hx
      exact Real.one_le_rpow ((one_le_div (hh x hx)).mpr (hs x hx).2) hk.le
    simpa using ha
  refine (integral_mono_ae hiq (hi.const_mul R).integrableOn hb').trans ?_
  rw [integral_const_mul]
  have ha := setIntegral_le_integral (s := Q) hi
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left (ha.trans hi') hp).trans_eq ?_
  unfold R
  ring

end Flows.Anosov.Records

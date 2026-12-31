module

public import Flows.Anosov.RelativeMotion.RelativeArcSeries
public import Flows.Anosov.Visits.VisitsPositiveBelow
public import Flows.Anosov.Visits.VisitsFiniteShift

/-! # A terminal point of controlled discounted integral -/

@[expose] public section
open Set Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {ρ C : ℝ}

/-- Positive measure below a threshold.
Allow an arbitrary set containing almost every point below the threshold. -/
theorem positive_below {X : Type} [MeasurableSpace X] {σ : Measure X} {f : X → ℝ≥0∞} {S : Set X}
    (hσ : σ univ = 1) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hi : (∫⁻ p, (f p)^ρ ∂σ) ≤ ENNReal.ofReal C)
    (hs : ∀ᵐ p ∂σ, f p ≤ ENNReal.ofReal ((C+1)^ρ⁻¹) → p ∈ S) :
    0 < σ S := by
  by_contra! hz
  have hn : ∀ᵐ p ∂σ, p ∉ S := by
    rw [ae_iff]
    simpa using le_zero_iff.mp hz
  have hl : ENNReal.ofReal (C+1) ≤ ∫⁻ p, (f p)^ρ ∂σ := by
    rw [← mul_one (ENNReal.ofReal _),← hσ,← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [hs,hn] with p hp hp'
    have hh := ENNReal.rpow_le_rpow (le_of_not_ge (mt hp hp')) hρ.le
    rwa [ENNReal.ofReal_rpow_of_nonneg (by positivity) hρ.le,
      Real.rpow_inv_rpow (by positivity) hρ.ne'] at hh
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one C) |>.not_ge (hl.trans hi)

/-- Choice of a point.
Use the normalized power estimate before translating the time origin. -/
theorem moment_point (A : Flow M) (hf : Continuous F) (hρ : 0 < ρ)
    (hC : 0 ≤ C) (H : ℝ) :
    ∃ K > 0, ∀ I : Set ℝ, MeasurableSet I → ∀ ν : Measure ℝ, ν I = 1 →
      ∀ p : ℝ → M, ∀ T : ℝ,
      (∫⁻ u in I, (improper A F (A.act T (p u)))^ρ ∂ν) ≤ ENNReal.ofReal C →
      ∃ u ∈ I, ∀ τ : ℝ, |τ| ≤ H →
        improper A F (A.act T (A.act τ (p u))) ≤ ENNReal.ofReal K := by
  let := A.compact
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hb (x) : |F x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x (mem_univ x)
  let D := (C+1)^ρ⁻¹
  have hD : 0 < D := by unfold D; positivity
  refine ⟨exp (B*H+B*H) * D,mul_pos (exp_pos _) hD,?_⟩
  intro I hI ν hν p T hi
  let f := fun u => improper A F (A.act T (p u))
  have h₁ : ν.restrict I univ = 1 := by simpa only [Measure.restrict_apply_univ] using hν
  have h₂ : 0 < ν.restrict I {u | u ∈ I ∧ f u ≤ ENNReal.ofReal D} := by
    apply positive_below (f := f) h₁ hρ hC hi
    filter_upwards [ae_restrict_mem hI] with u hu hh
    exact ⟨hu,hh⟩
  obtain ⟨u,hu,hf'⟩ := nonempty_of_measure_ne_zero h₂.ne'
  refine ⟨u,hu,?_⟩
  intro τ hτ
  have h₃ := mul_le_mul_of_nonneg_left hτ ((abs_nonneg _).trans (hb (p u)))
  have he : A.act T (A.act τ (p u)) = A.act τ (A.act T (p u)) := by
    rw [A.add,A.add,add_comm]
  rw [he,ENNReal.ofReal_mul (exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_right hf' _)
  exact improper_le fun s _ =>
    (abs_le.mp (shift_bound A hf hb τ s (A.act T (p u)))).2.trans (add_le_add h₃ h₃)

end Flows.Anosov.Relative

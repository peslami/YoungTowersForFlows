module

public import Flows.Anosov.RelativeMotion.RelativeIncrementContent
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Density of a dominated signed measure -/

@[expose] public section
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Relative
variable {X : Type} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {L : ℝ}

/-- Density bounds.
Test against measurable sets in both directions. -/
theorem density_ae {f : X → ℝ} (hf : Integrable f m)
    (h : ∀ s, MeasurableSet s → |∫ x in s, f x ∂m| ≤ L * m.real s) :
    ∀ᵐ x ∂m, |f x| ≤ L := by
  have h₁ := ae_le_of_forall_setIntegral_le hf (integrable_const L) (by
    intro s hs _
    rw [setIntegral_const,smul_eq_mul,mul_comm]
    exact (le_abs_self _).trans (h s hs))
  have h₂ := ae_le_of_forall_setIntegral_le (integrable_const (-L)) hf (by
    intro s hs _
    rw [setIntegral_const,smul_eq_mul,mul_comm,neg_mul]
    exact (abs_le.mp (h s hs)).1)
  filter_upwards [h₁,h₂] with x hx hy
  exact abs_le.mpr ⟨hy,hx⟩

/-- Bounded density.
Use absolute continuity and the Radon–Nikodym derivative. -/
theorem density_signed (σ : SignedMeasure X) (hL : 0 ≤ L)
    (hσ : ∀ s, ‖σ s‖ₑ ≤ ENNReal.ofReal L * m s) :
    ∃ f : X → ℝ, Measurable f ∧ Integrable f m ∧ (∀ x, |f x| ≤ L) ∧
      ∀ s, MeasurableSet s → σ s = ∫ x in s, f x ∂m := by
  have ha : σ ≪ᵥ m.toENNRealVectorMeasure := by
    refine VectorMeasure.AbsolutelyContinuous.mk fun s hs hm => ?_
    rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hm
    have hh := hσ s
    simpa [hm] using hh
  let g := σ.rnDeriv m
  have hi : Integrable g m := σ.integrable_rnDeriv m
  have hg : Measurable g := σ.measurable_rnDeriv m
  have he (s) (hs : MeasurableSet s) : σ s = ∫ x in s, g x ∂m := by
    calc
      _ = (m.withDensityᵥ g) s := congrArg (fun ν : SignedMeasure X => ν s)
        (σ.withDensityᵥ_rnDeriv_eq m ha).symm
      _ = _ := withDensityᵥ_apply hi hs
  have hb := density_ae (L := L) hi (by
    intro s hs
    rw [← he s hs,← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL measureReal_nonneg),
      ENNReal.ofReal_mul hL,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← Real.norm_eq_abs,ofReal_norm]
    exact hσ s)
  let f := fun x => if |g x| ≤ L then g x else 0
  have hf : g =ᵐ[m] f := hb.mono fun _ hx => (ite_eq_left hx).symm
  refine ⟨f,hg.ite (measurableSet_le (continuous_abs.measurable.comp hg) measurable_const) measurable_const,hi.congr hf,
    ?_,fun s hs => (he s hs).trans (setIntegral_congr_ae hs ?_)⟩
  · intro x
    unfold f
    split_ifs with hx
    · exact hx
    simpa using hL
  exact hf.mono fun _ h _ => h

end Flows.Anosov.Relative

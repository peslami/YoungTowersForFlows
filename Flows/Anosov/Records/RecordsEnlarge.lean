module

public import Flows.Anosov.Records.RecordsTerminalPower
public import Flows.Anosov.Records.RecordsRatio
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Enlarging a sublevel set -/

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace Flows.Anosov.Records
variable {X : Type} {Q : Set X} {n k : ℕ} {x : X}
    {h : ℕ → X → ℝ} {cell : ℕ → X → Set X} {D : ℝ}

open scoped ENNReal
variable [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {g : X → ℝ} {B : X → ℝ≥0∞} {C L ρ : ℝ}

/-- Terminal sublevel.
Bound the measure of the complement by the power integral. -/
theorem half_terminal (hu : ν.real univ = 1) (hc : 0 < C) (hr : 0 < ρ)
    (hg : ∀ᵐ x ∂ν, 0 ≤ g x)
    (hi : Integrable (fun x => (g x)^ρ) ν) (hb : (∫ x, (g x)^ρ ∂ν) ≤ C) :
    1/2 ≤ ν.real {x | g x ≤ (2*C)^ρ⁻¹} := by
  let E := {x | 2*C ≤ (g x)^ρ}
  have he : 2*C * ν.real E ≤ C :=
    (mul_meas_ge_le_integral_of_nonneg (hg.mono fun _ hx =>
      Real.rpow_nonneg hx ρ) hi _).trans hb
  have he' : ν.real E ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*C by positivity)
    linarith
  have hs : univ ⊆ E ∪ {x | g x ≤ (2*C)^ρ⁻¹} := by
    intro x _
    by_cases hx : g x ≤ (2*C)^ρ⁻¹
    · exact Or.inr hx
    left
    have hw := Real.rpow_le_rpow (by positivity) (le_of_not_ge hx) hr.le
    rwa [← Real.rpow_mul (by positivity),inv_mul_cancel₀ hr.ne',Real.rpow_one] at hw
  have hm := (measureReal_mono (μ := ν) hs).trans (measureReal_union_le _ _)
  rw [hu] at hm
  linarith only [hm,he']

/-- Enlarged level.
Keep the original set and cover at least half the normalized measure. -/
theorem enlarge {Z : Set X} {b : ℝ} (hz : ∀ x ∈ Z, B x ≤ ENNReal.ofReal b)
    (hu : ν.real univ = 1) (hc : 0 < C) (hr : 0 < ρ) (hl : 0 ≤ L)
    (hg : ∀ᵐ x ∂ν, 0 ≤ g x) (hi : Integrable (fun x => (g x)^ρ) ν)
    (hb : (∫ x, (g x)^ρ ∂ν) ≤ C)
    (hs : ∀ᵐ x ∂ν, B x ≤ ENNReal.ofReal (L*(1+g x))) :
    let Z' := {x | B x ≤ ENNReal.ofReal (max b (L*(1+(2*C)^ρ⁻¹)))}
    Z ⊆ Z' ∧ 1/2 ≤ ν.real Z' := by
  refine ⟨fun x hx => (hz x hx).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),?_⟩
  refine (half_terminal hu hc hr hg hi hb).trans (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae ?_))
  filter_upwards [hs] with x hx hh
  exact hx.trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hh) hl).trans (le_max_right _ _)))

end Flows.Anosov.Records

module

public import Flows.Anosov.Records.RecordsReadImages

/-! # Combining the two marginal bounds -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
variable {X : Type} [MeasurableSpace X] {E : Set X} {K m θ U : ℝ}

/-- Image estimate.
Bound the origin and weighted destination masses together. -/
def ImageBound (L : Measure (X × X × ℝ)) (E : Set X) (m θ K U : ℝ) :=
  L (E ×ˢ univ ×ˢ univ) + ENNReal.ofReal (m^θ) * L (univ ×ˢ E ×ˢ Ici m) ≤
    ENNReal.ofReal (K*U)

/-- Cancellation of the power.
Multiply the tail estimate by its threshold power. -/
theorem remove_power (hm : 0 < m) {r : ℝ≥0∞}
    (h : r ≤ ENNReal.ofReal (K * m^(-θ) * U)) :
    ENNReal.ofReal (m^θ) * r ≤ ENNReal.ofReal (K*U) := by
  refine (mul_le_mul_right h (ENNReal.ofReal (m^θ))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),Real.rpow_neg hm.le]
  congr 1
  have hp := Real.rpow_pos_of_pos hm θ
  field_simp

/-- One common constant.
Add the bounds for both masses. -/
theorem combine_masses (hk : 0 ≤ K) (hu : 0 ≤ U) {L : Measure (X × X × ℝ)}
    (ho : L (E ×ˢ univ ×ˢ univ) ≤ ENNReal.ofReal ((1+K)*U))
    (hd : ENNReal.ofReal (m^θ) * L (univ ×ˢ E ×ˢ Ici m) ≤ ENNReal.ofReal (K*U)) :
    ImageBound L E m θ (1+2*K) U := by
  refine (add_le_add ho hd).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

variable {J : Type} [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {ν : Measure X} [IsFiniteMeasure ν] {ι : J → Type} [∀ j, Countable (ι j)]
    (D : ∀ j, Stopping ν (ι j)) (M : J → ℝ) {w : X → ℝ} {Z : Set X} {label : X → J}

/-- Both images from one tail estimate.
Use equality of the two coordinate marginals. -/
theorem images (h : Measurable label) (hw : Integrable w ν) (hn : ∀ᵐ x ∂ν, 0 ≤ w x)
    (he : MeasurableSet E) (hp : ∀ j, 1 ≤ M j) (hm : 1 ≤ m) (hk : 0 ≤ K)
    (hb : ∀ t : ℝ, 1 ≤ t →
      mixture D M (fun j => ∫ v in (label ⁻¹' {j}) ∩ Z, w v ∂ν) (E ×ˢ univ ×ˢ Ici t) ≤
        ENNReal.ofReal (K * t^(-θ) * ∫ v in E, w v ∂ν)) :
    let μ := joint D M label (initialWeight ν w Z)
    ImageBound (firstImage μ) E m θ (1+2*K) (∫ v in E, w v ∂ν) ∧
    ImageBound (secondImage μ) E m θ (1+2*K) (∫ v in E, w v ∂ν) := by
  intro μ
  obtain ⟨ho,hd,ho',hd'⟩ := image_masses D M (Z := Z) h hw hn he hp m
  have hu : 0 ≤ ∫ v in E, w v ∂ν := integral_nonneg_of_ae (ae_restrict_of_ae hn)
  have h₁ := hb 1 le_rfl
  rw [Real.one_rpow,mul_one] at h₁
  constructor
  · apply combine_masses hk hu
    · rw [ho]
      apply ENNReal.ofReal_le_ofReal
      refine (setIntegral_mono_set (s := E ∩ Z) (t := E) hw.integrableOn (ae_restrict_of_ae hn)
        (Filter.Eventually.of_forall (fun _ hx => hx.1))).trans ?_
      nlinarith
    rw [hd]
    exact remove_power (zero_lt_one.trans_le hm) (hb m hm)
  apply combine_masses hk hu
  · rw [ho']
    exact h₁.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  rw [hd']
  split_ifs with hle
  · rw [le_antisymm hle hm,Real.one_rpow,ENNReal.ofReal_one,one_mul]
    exact h₁
  rw [mul_zero]
  exact bot_le

end Flows.Anosov.Records

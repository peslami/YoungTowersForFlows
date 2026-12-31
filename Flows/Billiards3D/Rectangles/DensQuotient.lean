import Flows.Billiards3D.Rectangles.DensRelative

/-! # DensQuotient -/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Density
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- On each measurable agreement set, the restricted
exchange bound controls the quotient of the two product densities. -/
theorem quotient_ae {H : X × Y → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hH : Measurable H) (hp : ∀ p, 0 < H p)
    {s : Set ((X × Y) × (X × Y))} (hs : MeasurableSet s)
    (he : exchange ⁻¹' s = s) {m : Measure (X × Y)}
    (hm : m = (μ.prod ν).withDensity (fun p => ENNReal.ofReal (H p)))
    (h : ((m.prod m).restrict s).map exchange ≤ ENNReal.ofReal (1+t) • (m.prod m).restrict s) :
    ∀ᵐ p ∂(μ.prod ν).prod (μ.prod ν), p ∈ s →
      |H p.1 * H p.2 / (H (p.1.1,p.2.2) * H (p.2.1,p.1.2)) - 1| ≤ t := by
  rw [hm,prod_withDensity hH.ennreal_ofReal hH.ennreal_ofReal] at h
  have ha := restricted (preserves μ ν) exchange_twice hs he
    ((hH.ennreal_ofReal.comp measurable_fst).mul (hH.ennreal_ofReal.comp measurable_snd)) h
  filter_upwards [ha] with p h₀ hs'
  have h₁ := h₀ hs'
  simp only [Pi.mul_apply,Function.comp_apply,exchange,← ENNReal.ofReal_mul (hp _).le] at h₁
  rw [mul_comm (H (p.1.1,p.2.2))]
  exact relative ht (mul_pos (hp _) (hp _)) (mul_pos (hp _) (hp _)) h₁.1 h₁.2

end Flows.Billiards3D.Section.Density

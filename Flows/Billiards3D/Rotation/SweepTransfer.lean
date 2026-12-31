import Flows.Billiards3D.Rotation.SweepMeasure

/-! # Real test functions and the normalized incoming measure -/

open Billiard3D MeasureTheory Set Metric Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {m ψ : E2 → ℝ} {κ : ℝ → ℝ}
local notation "Y" => E2 × E2 × ℝ


variable {M : Type} [MeasurableSpace M] {μ : Measure M} {ρ : M → ℝ}
  {P : M → M} {W : Y → M}

/-- The two images of the weighted measures agree. -/
theorem image_eq (hm : UnitWeight m) (hp : UnitWeight ψ) (hk : UnitWeight κ)
    (hr : Measurable ρ) (hP : Measurable P) (hW : Measurable W)
    (he : ∀ G : M → ℝ≥0∞, Measurable G →
      (∫⁻ p, ENNReal.ofReal (ρ p) * G (P p) ∂μ) =
        ∫⁻ u, ∫⁻ a, ∫⁻ s, ENNReal.ofReal (m u*ψ a*κ s) * G (W (u,a,s))) :
    (μ.withDensity (fun p => ENNReal.ofReal (ρ p))).map P =
      (parameters m ψ κ).map W := by
  ext A hA
  let F := A.indicator (fun _ => (1:ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hA
  have h (ν : Measure M) : (∫⁻ p, F p ∂ν) = ν A := by
    unfold F
    rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply_univ,one_mul]
  rw [← h,← h ((parameters m ψ κ).map W),lintegral_map hF hP,lintegral_map hF hW,
    lintegral_withDensity_eq_lintegral_mul _ hr.ennreal_ofReal (show Measurable (fun x => F (P x)) from hF.comp hP),
    parameters_integral hm hp hk (show Measurable (fun x => F (W x)) from hF.comp hW)]
  exact he F hF

/-- Bounded real tests on the common image. -/
theorem image_real (hm : UnitWeight m) (hp : UnitWeight ψ) (hk : UnitWeight κ)
    (hr : Measurable ρ) (hn : ∀ p, 0 ≤ ρ p) (hP : Measurable P) (hW : Measurable W)
    (he : (μ.withDensity (fun p => ENNReal.ofReal (ρ p))).map P =
      (parameters m ψ κ).map W)
    {G : M → ℝ} (hg : Measurable G) {D : ℝ} (hb : ∀ p, |G p| ≤ D) :
    (∫ p, ρ p * G (P p) ∂μ) = ∫ a, ψ a * ∫ s, κ s * ∫ u, m u * G (W (u,a,s)) := by
  have : IsFiniteMeasure (parameters m ψ κ) :=
    ⟨by rw [parameters_total hm hp hk]; exact ENNReal.one_lt_top⟩
  have hi : Integrable (fun x => G (W x)) (parameters m ψ κ) :=
    (integrable_const D).mono' (hg.comp hW).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb (W x))
  rw [← parameters_real hm hp hk hi,← integral_map hW.aemeasurable hg.aestronglyMeasurable,
    ← he,integral_map hP.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

end Flows.Billiards3D.Front.Rotation

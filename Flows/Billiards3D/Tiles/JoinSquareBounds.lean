import Flows.Billiards3D.Tiles.JoinIncrementSquares

/-! # The estimates on a square after restricting the marginal -/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u x v : Plane} {b w : ℝ}

/-- Subsquare bounds in restriction coordinates.
The restricted measure has its original mass. The square estimates
are expressed relative to this mass. -/
structure SquareBounds (μ : Measure X) (F : X → Plane) (u : Plane) (b δ c D : ℝ) : Prop where
  measurable : Measurable F
  positive : 0 < μ univ
  inside : ∀ᵐ x ∂μ, F x ∈ square u b
  bounds : ∀ p d, δ/200 ≤ d → Subsquare u b p d →
    μ (F ⁻¹' square p d) ∈ Icc
      (ENNReal.ofReal (c*(d/b)^2) * μ univ) (ENNReal.ofReal (D*(d/b)^2) * μ univ)

variable {F : X → Plane} {δ c D : ℝ}

/-- Restriction to a retained product.
Use the normalized marginal estimates of Lemma 21.4(ii), then restore the
original total mass of the restricted measure. -/
theorem square_restrict [IsFiniteMeasure μ] {I : Set X} (hf : Measurable F)
    (hi : MeasurableSet I) (hp : 0 < μ.real (I ∩ F ⁻¹' square u b))
    (h : ∀ p d, δ/200 ≤ d → Subsquare u b p d →
      let B := I ∩ F ⁻¹' square u b
      ((μ B)⁻¹ • μ.restrict B).real (I ∩ F ⁻¹' square p d) ∈
        Icc (c*(d/b)^2) (D*(d/b)^2)) :
    SquareBounds (μ.restrict (I ∩ F ⁻¹' square u b)) F u b δ c D := by
  let B := I ∩ F ⁻¹' square u b
  have hb := hi.inter (hf (square_measurable u b))
  refine ⟨hf, ?_, (ae_restrict_mem hb).mono (fun _ hx => hx.2), ?_⟩
  · rw [Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos_iff.mp hp |>.1
  intro p d hd hs
  obtain ⟨_,hm,ht⟩ := restrictions hi hf hs
  have he := h p d hd hs
  dsimp only at he
  rw [normalized hm ht] at he
  have he' : F ⁻¹' square p d ∩ B = I ∩ F ⁻¹' square p d :=
    Set.ext fun _ => ⟨fun hx => ⟨hx.2.1,hx.1⟩,fun hx => ⟨hx.2,ht hx⟩⟩
  rw [Measure.restrict_apply (hf (square_measurable p d)),he',Measure.restrict_apply_univ]
  have h₁ := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hp).mp he.1)
  have h₂ := ENNReal.ofReal_le_ofReal ((div_le_iff₀ hp).mp he.2)
  rw [ENNReal.ofReal_mul' hp.le,ofReal_measureReal,ofReal_measureReal] at h₁ h₂
  exact ⟨h₁,h₂⟩

end Flows.Billiards3D.Section

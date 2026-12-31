import Flows.Billiards3D.Tiles.JoinIncrementMass

/-! # The family of triples on a single product -/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u x v : Plane} {b w : ℝ}

/-- Mass bounds for the allowed increments.
This records the two fiber estimates before integrating over either
of the past coordinates. -/
structure Selected (μ : Measure X) (R : Set (X × X)) (C : ℝ≥0∞) : Prop where
  measurable : MeasurableSet R
  bounds : ∃ a : ℝ≥0∞, 0 < a ∧ a ≠ ∞ ∧
    (∀ᵐ x ∂μ, a ≤ μ (Prod.mk x ⁻¹' R)) ∧
    (∀ᵐ t ∂μ, μ ((fun x => (x,t)) ⁻¹' R) ≤ C*a)

variable [IsFiniteMeasure μ] {F : X → Plane} {δ c D : ℝ} {R : Set (X × X)} {C : ℝ≥0∞}

/-- The increments satisfy the two fiber bounds. -/
theorem SquareBounds.selected (h : SquareBounds μ F u b δ c D) (hw : 0 < w)
    (hs : 4*w ≤ b) (hd : δ ≤ w) (hc : 0 < c) :
    Selected μ (stepsOf F u b w) (ENNReal.ofReal (factor c D)) := by
  have hb : 0 < b := by linarith only [hs,hw]
  exact ⟨increment_meas h.measurable u b w,threshold μ c w b,
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' h.positive.ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
    h.forward hw hs hd,ae_of_all _ (h.reverse hw hs hd hc)⟩

/-- Normalization of almost every triple measure. -/
theorem Selected.mass (h : Selected μ R C) :
    ∀ᵐ x ∂μ, triples μ R x univ = 1 := by
  obtain ⟨a,ha,_,hl,_⟩ := h.bounds
  exact hl.mono fun _ hx => triples_mass (ha.trans_le hx)

/-- Domination of the second endpoint in one product. -/
theorem Selected.domination (h : Selected μ R C) {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, ∫⁻ u, g u ∂target μ R x ∂μ ≤ C * ∫⁻ u, g u ∂μ := by
  obtain ⟨a,ha,ha',hl,hu⟩ := h.bounds
  exact target_bound h.measurable ha ha' hl hu hg

end Flows.Billiards3D.Section

module

public import Flows.Framework.Cancellation.AverageGap

/-! # Cost of the height increment outside the covered boxes -/

@[expose] public section
open MeasureTheory Set Function
open scoped ENNReal
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
variable {G : Boxes.Data X Y} {Z : Set X} {weights : Set (X → ℝ≥0∞)} {w : X → ℝ≥0∞}
    {C α r L K : ℝ} {W : X × (ℕ → ι) → ℝ → ℝ}

/-- Uncovered symbolic points.
Projection of the past preserves the future restriction and tests
membership in the geometric union of boxes. -/
theorem symbolic_uncovered (G : Boxes.Data X Y) (Z : Set X) :
    (Z ×ˢ univ) \ (V.symbolicBoxes G).covered =
      Prod.map id V.π ⁻¹' ((Z ×ˢ univ) \ G.covered) := by
  rw [V.symbolic_covered]
  rfl

/-- Weighted mass outside the boxes.
Apply the bound for inverse images once to the whole uncovered set. -/
theorem uncovered_mass (hg : Boxes.Geometry T.ν V.stableMeasure Z weights C α r G)
    (hw' : w ∈ weights) (hC : 0 ≤ C) (hr : 0 < r) (hL : 0 < L)
    (hpre : ∀ S : Set (X × Y), V.weightedBase w (Prod.map id V.π ⁻¹' S) ≤
      ENNReal.ofReal L * ((T.ν.withDensity w).prod V.stableMeasure) S) :
    (V.weightedBase w).real ((Z ×ˢ univ) \ (V.symbolicBoxes G).covered) ≤ L * (C * r^α) := by
  rw [V.symbolic_uncovered,measureReal_def]
  have hu := (hpre ((Z ×ˢ univ) \ G.covered)).trans
    (mul_le_mul_right (hg.uncovered w hw') _)
  rw [← ENNReal.ofReal_mul hL.le] at hu
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ L * (C * r^α) by positivity)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hu

/-- Shift norm over a restricted base.
The difference of two translates costs at most twice the height
bound `K` at each base point. Integrate without renormalizing. -/
theorem shiftEnergy_restrict {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    [IsFiniteMeasure m] {F : Ω → ℝ → ℝ}
    (hm : Measurable (uncurry F)) (hf : ∀ p, HeightBound (F p) K) (hK : 0 ≤ K)
    (S : Set Ω) (t : ℝ) :
    Real.sqrt (∫ p in S, shiftEnergy (F p) t ∂m) ≤ Real.sqrt (m.real S) * (2*K) := by
  have hi := (shiftEnergy_product (m := m.restrict S) hm hf t).1
  have hu := integral_mono hi (integrable_const ((2*K)^2)) fun p =>
    ((hf p).energy (hm.comp (measurable_const.prodMk measurable_id)) t).2.2
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at hu
  refine (Real.sqrt_le_sqrt hu).trans_eq ?_
  rw [Real.sqrt_mul measureReal_nonneg,Real.sqrt_sq (by positivity)]

/-- Translation cost outside the boxes.
Combine the weighted mass of the uncovered set with the uniform
height bound `K` for the profile `W`. -/
theorem uncovered_energy [IsFiniteMeasure (V.weightedBase w)]
    (hg : Boxes.Geometry T.ν V.stableMeasure Z weights C α r G)
    (hw' : w ∈ weights) (hC : 0 ≤ C) (hr : 0 < r) (hL : 0 < L)
    (hpre : ∀ S : Set (X × Y), V.weightedBase w (Prod.map id V.π ⁻¹' S) ≤
      ENNReal.ofReal L * ((T.ν.withDensity w).prod V.stableMeasure) S)
    (hm : Measurable (uncurry W)) (hf : ∀ p, HeightBound (W p) K) (hK : 0 ≤ K) (t : ℝ) :
    Real.sqrt (∫ p in (Z ×ˢ univ) \ (V.symbolicBoxes G).covered,
      shiftEnergy (W p) t ∂V.weightedBase w) ≤ Real.sqrt (L * (C * r^α)) * (2*K) :=
  (shiftEnergy_restrict hm hf hK _ t).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (V.uncovered_mass hg hw' hC hr hL hpre)) (by positivity))

end
end Flows.Framework.YoungStructure.Realization

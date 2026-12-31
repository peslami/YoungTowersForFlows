import Flows.Billiards3D.Tiles.TileFlux

/-! # TileOutgoing -/

open Billiard3D Real MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.PairFrame
variable (F : PairFrame)

/-- The projected area of a measurable set is
the volume of its preimage in the two disks, with one constant. -/
theorem projected :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ s : Set (E3 × E3), MeasurableSet s →
      (∫⁻ x in s, F.weight x ∂F.surfacePair) = c * volume (F.read ⁻¹' s ∩ F.disks) := by
  obtain ⟨c,hc,hc',h⟩ := F.disk_integral
  refine ⟨c,hc,hc',fun s hs => ?_⟩
  have ht := h (s.indicator (fun _ => 1)) (measurable_const.indicator hs)
  have h₁ (x : E3 × E3) :
      s.indicator (fun _ => (1:ℝ≥0∞)) x * F.weight x = s.indicator F.weight x := by
    by_cases hx : x ∈ s <;> simp [hx]
  have h₂ (p : Coordinates) : s.indicator (fun _ => (1:ℝ≥0∞)) (F.read p) =
      (F.read ⁻¹' s).indicator (fun _ => (1:ℝ≥0∞)) p := by
    by_cases hp : F.read p ∈ s <;> simp [hp]
  simp_rw [h₁,h₂] at ht
  rw [lintegral_indicator hs,lintegral_indicator (F.continuous_read.measurable hs),
    setLIntegral_const,Measure.restrict_apply (F.continuous_read.measurable hs),one_mul] at ht
  exact ht

/-- Compare outgoing collision measure with
ordinary volume on a patch of the two caps. The normalization
precedes the choice of the patch and the incidence bound. -/
theorem outgoing :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ s : Set (E3 × E3), MeasurableSet s →
      s ⊆ F.cap → ∀ δ : ℝ, (∀ x ∈ s, δ ≤ ⟪x.2,F.r⁻¹ • (x.1-F.o)⟫) →
        outMeasure F.o F.r s ∈ Icc
          (ENNReal.ofReal δ * (c * volume (F.read ⁻¹' s ∩ F.disks)))
          (4 * (c * volume (F.read ⁻¹' s ∩ F.disks))) := by
  obtain ⟨c,hc,hc',h⟩ := F.projected
  refine ⟨c,hc,hc',fun s hs ht δ hd => ?_⟩
  rw [← h s hs,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (by simp),outMeasure,withDensity_apply _ hs]
  constructor
  · exact setLIntegral_mono' hs (fun x hx => (F.flux_bounds (ht hx) (hd x hx)).1)
  exact setLIntegral_mono' hs (fun x hx => (F.flux_bounds (ht hx) (hd x hx)).2)

end Flows.Billiards3D.Section.PairFrame

import Flows.Billiards3D.Flow.VolumeSection
import Flows.Billiards3D.Flow.VolumeLift

/-! # VolumeDisintegration -/

open Set MeasureTheory Billiard3D Billiard3D.Table
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Volume

local notation "Ω" => E3 × E3
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] (π : Ω → M)
  (metric : ∀ x ∈ T.config ×ˢ Metric.sphere (0 : E3) 1,
    ∀ y ∈ T.config ×ˢ Metric.sphere (0 : E3) 1,
      dist (π x) (π y) = ⨅ v, dist x (tshift v y))

/-- Integrate a signed test in elapsed time at fixed
outgoing collision state. -/
def segmentIntegral (T : Table) (π : Ω → M) (k : M → ℝ) (x : Ω) :=
  ∫ s in Ico 0 (T.tau1 x), k (π (flow0 s x)) ∂volume

include metric

/-- Integrable segment. -/
theorem integrable_segment (borel : Measurable π) (hT : T.FiniteHorizon)
    {k : M → ℝ} (hk : Integrable k ((flowVolume T).map π)) :
    Integrable (segmentIntegral T π k) T.mu := by
  have := section_finite hT
  have hi := (integrable_map_measure hk.aestronglyMeasurable borel.aemeasurable).mp hk
  apply (flight_integrable hT hi).integral_prod_left.congr
  filter_upwards [ae_mu] with x hx
  rw [segmentIntegral,← integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  filter_upwards with s
  change (Ico 0 (T.tau1 x)).indicator (fun s => k (π (flight x s))) s = _
  by_cases hs : s ∈ Ico 0 (T.tau1 x)
  · rw [indicator_of_mem hs,indicator_of_mem hs,project_flight π metric hx hs]
  rw [indicator_of_notMem hs,indicator_of_notMem hs]

/-- Signed volume disintegration before subdivision.
The integrations are in time, outgoing velocity and normal, in that order. -/
theorem disintegrate (borel : Measurable π) (hT : T.FiniteHorizon)
    {k : M → ℝ} (hk : Integrable k ((flowVolume T).map π)) :
    (∫ y, k y ∂((flowVolume T).map π)) = (meanTime T)⁻¹ *
      (((T.cellMeasure univ)⁻¹).toReal * ∑ i, T.radius i ^ 2 *
        ∫ n, ∫ p, (cosine (n,p)).toReal * segmentIntegral T π k (entry T i (n,p))
          ∂area ∂area) := by
  rw [← integral_section hT (integrable_segment π metric borel hT hk)]
  exact integral_model π metric borel hT hk

/-- The set of admissible heights may depend on both the
normal and the velocity. The assertion holds separately on each
obstacle, for almost every normal with respect to sphere area. -/
theorem hemisphere_ae (borel : Measurable π) (hT : T.FiniteHorizon)
    {A : Set M} (ha : MeasurableSet A) (h : ∀ᵐ y ∂(flowVolume T).map π, y ∈ A)
    (i : Fin T.k) :
    ∀ᵐ n ∂area, ∀ᵐ p ∂area, 0 < ⟪n,p⟫ →
      ∀ᵐ s ∂volume.restrict (Ico 0 (T.tau1 (entry T i (n,p)))),
        π (flow0 s (entry T i (n,p))) ∈ A :=
  section_ae (model_ae π metric borel hT ha h) i

omit metric [MetricSpace M] in
/-- Measurable segment. -/
theorem measurable_segment (T : Table) (borel : Measurable π) {k : M → ℝ}
    (hk : Measurable k) : Measurable (segmentIntegral T π k) := by
  have hm : Measurable (fun z : Ω × ℝ => k (π (flow0 z.2 z.1))) :=
    hk.comp (borel.comp straight_meas)
  have he : segmentIntegral T π k = fun x =>
      ∫ s, (strip T).indicator (fun z : Ω × ℝ => k (π (flow0 z.2 z.1))) (x,s) := by
    ext x
    rw [segmentIntegral,← integral_indicator measurableSet_Ico]
    rfl
  rw [he]
  exact (hm.indicator (strip_measurable T)).stronglyMeasurable.integral_prod_right'.measurable

end Flows.Billiards3D.Volume

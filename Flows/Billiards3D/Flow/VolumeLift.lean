import Flows.Billiards3D.Flow.VolumeSigned

/-! # VolumeLift -/

open Set MeasureTheory Billiard3D Billiard3D.Table
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Volume

local notation "Ω" => E3 × E3
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] (π : Ω → M)
  (metric : ∀ x ∈ T.config ×ˢ Metric.sphere (0 : E3) 1,
    ∀ y ∈ T.config ×ˢ Metric.sphere (0 : E3) 1,
      dist (π x) (π y) = ⨅ v, dist x (tshift v y))

include metric

omit [MeasurableSpace M] in
/-- Reduction to the unit cube preserves the projected point
throughout the half-open flight interval, including time zero. -/
theorem project_flight {x : Ω} (hx : x ∈ T.MPos) {s : ℝ} (hs : s ∈ Ico 0 (T.tau1 x)) :
    π (flight x s) = π (flow0 s x) := by
  have good (y : Ω) (hy : y ∈ T.MPos) (ht : s < T.tau1 y) :
      flow0 s y ∈ T.config ×ˢ Metric.sphere 0 1 := by
    have h := flow0_mem_Omega (M_subset_Omega (MPos_subset_M hy)) hs.1
      (fun h => ht.not_ge h.2)
    exact ⟨h.1,by rw [Metric.mem_sphere,dist_zero_right]; exact h.2.1⟩
  obtain ⟨v,hv⟩ := reduce_shift (flow0 s x)
  have h : flight x s ∈ T.config ×ˢ Metric.sphere 0 1 := by
    rw [flight,hv,← flow0_tshift]
    exact good _ (mem_MPos_tshift.mpr hx) (by rw [tau1_tshift]; exact hs.2)
  apply dist_le_zero.mp
  rw [metric _ h _ (good x hx hs.2)]
  exact (ciInf_le ⟨0,by rintro _ ⟨w,rfl⟩; exact dist_nonneg⟩ v).trans_eq
    (by rw [flight,hv,dist_self])

/-- Integrate in the periodic model without choosing a
fundamental domain for each flight. -/
theorem integral_model (borel : Measurable π) (hT : T.FiniteHorizon) {k : M → ℝ} (hk : Integrable k ((flowVolume T).map π)) :
    (∫ y, k y ∂((flowVolume T).map π)) = (meanTime T)⁻¹ *
      ∫ x, ∫ s in Ico 0 (T.tau1 x), k (π (flow0 s x)) ∂volume ∂T.mu := by
  have hi := (integrable_map_measure hk.aestronglyMeasurable borel.aemeasurable).mp hk
  erw [integral_map borel.aemeasurable hk.aestronglyMeasurable,integral_flight hT hi]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_mu] with x hx
  apply setIntegral_congr_fun measurableSet_Ico
  intro s hs
  exact congrArg k (project_flight π metric hx hs)

/-- A full set in the periodic model pulls back to almost every
time on almost every flight. -/
theorem model_ae (borel : Measurable π) (hT : T.FiniteHorizon) {A : Set M}
    (ha : MeasurableSet A) (h : ∀ᵐ y ∂(flowVolume T).map π, y ∈ A) :
    ∀ᵐ x ∂T.mu, ∀ᵐ s ∂volume.restrict (Ico 0 (T.tau1 x)), π (flow0 s x) ∈ A := by
  have := section_finite hT
  have hm : ∀ᵐ y ∂flowVolume T, π y ∈ A :=
    (ae_map_iff borel.aemeasurable ha).mp h
  have he := (preserving hT).quasiMeasurePreserving.ae (Measure.ae_smul_measure hm _)
  rw [ae_restrict_iff' (strip_measurable T)] at he
  filter_upwards [ae_mu,Measure.ae_ae_of_ae_prod he] with x hx h'
  rw [ae_restrict_iff' measurableSet_Ico]
  filter_upwards [h'] with s hs
  intro ht
  rw [← project_flight π metric hx ht]
  exact hs ht

end Flows.Billiards3D.Volume

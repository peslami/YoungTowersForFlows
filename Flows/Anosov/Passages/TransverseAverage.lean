module

public import Flows.Anosov.Passages.TransverseInvariant

/-! # Averaging over time translations -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Transverse
open Flow
variable {ρ : Measure Coordinates} {S V : Set Coordinates} {I : Set ℝ}

/-- Integral at initial points.
The allowed translations at a fixed starting point have the length of the time interval. -/
theorem start_mass (ρ : Measure Coordinates) (hm : MeasurableSet S) (hi : MeasurableSet I) :
    (ρ.prod volume) {p : Coordinates × ℝ | p.1 ∈ S ∧ p.1.2+p.2 ∈ I} =
      volume I * ρ S := by
  let U := {p : Coordinates × ℝ | p.1 ∈ S ∧ p.1.2+p.2 ∈ I}
  have hu : MeasurableSet U := (hm.preimage measurable_fst).inter
    (hi.preimage (measurable_fst.snd.add measurable_snd))
  have he : (fun z => volume (Prod.mk z ⁻¹' U)) = S.indicator (fun _ => volume I) := by
    funext z
    by_cases hz : z ∈ S
    · have hg : Prod.mk z ⁻¹' U = (fun t : ℝ => z.2 + t) ⁻¹' I := by
        ext
        simp [U,hz]
      rw [hg,indicator_of_mem hz]
      exact (measurePreserving_add_left volume z.2).measure_preimage hi.nullMeasurableSet
    have hg : Prod.mk z ⁻¹' U = ∅ := by ext; simp [U,hz]
    rw [hg,measure_empty,indicator_of_notMem hz]
  rw [Measure.prod_apply hu,he,lintegral_indicator hm,setLIntegral_const]

/-- Integral at final points.
Reverse the translations to measure the time section above each label. -/
theorem end_mass (hm : MeasurableSet S) (hv : MeasurableSet V) (hρ : ∀ᵐ z ∂ρ, z ∈ V) :
    (ρ.prod volume) {p : Coordinates × ℝ | p.1 ∈ V ∧ (p.1.1,p.1.2-p.2) ∈ S} =
      ((ρ.map Prod.fst).prod volume) S := by
  let U := {p : Coordinates × ℝ | p.1 ∈ V ∧ (p.1.1,p.1.2-p.2) ∈ S}
  have hu : MeasurableSet U := (hv.preimage measurable_fst).inter
    (hm.preimage (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)))
  rw [Measure.prod_apply hu,Measure.prod_apply hm,
    lintegral_map (measurable_measure_prodMk_left hm) measurable_fst]
  apply lintegral_congr_ae
  filter_upwards [hρ] with z hz
  have he : Prod.mk z ⁻¹' U = (fun t : ℝ => z.2 - t) ⁻¹' (Prod.mk z.1 ⁻¹' S) := by
    ext
    simp [U,hz]
  rw [he]
  exact (volume.measurePreserving_sub_left z.2).measure_preimage
    (hm.preimage measurable_prodMk_left).nullMeasurableSet

/-- Product identity by integration in time.
Integrate the translation identity over all displacements in the two orders. -/
theorem average [IsFiniteMeasure ρ] (hm : MeasurableSet S) (hv : MeasurableSet V) (hi : MeasurableSet I)
    (hρ : ∀ᵐ z ∂ρ, z ∈ V)
    (ht : ∀ t : ℝ, ρ {z | z ∈ S ∧ z.2+t ∈ I} = ρ {z | z ∈ V ∧ (z.1,z.2-t) ∈ S}) :
    volume I * ρ S = ((ρ.map Prod.fst).prod volume) S := by
  have ha : MeasurableSet {p : Coordinates × ℝ | p.1 ∈ S ∧ p.1.2+p.2 ∈ I} :=
    (hm.preimage measurable_fst).inter (hi.preimage (measurable_fst.snd.add measurable_snd))
  have hb : MeasurableSet {p : Coordinates × ℝ | p.1 ∈ V ∧ (p.1.1,p.1.2-p.2) ∈ S} :=
    (hv.preimage measurable_fst).inter
      (hm.preimage (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)))
  rw [← start_mass ρ hm hi,← end_mass hm hv hρ,Measure.prod_apply_symm ha,Measure.prod_apply_symm hb]
  exact lintegral_congr fun t => ht t

end Flows.Anosov.Transverse

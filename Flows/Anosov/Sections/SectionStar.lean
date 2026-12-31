module

public import Flows.Anosov.Sections.SectionWeightedEndpoints

/-! # Single-box displacement for the recurrent family -/

@[expose] public section
open Set Filter MeasureTheory Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Records
variable {I J Jplus Z : Set ℝ} {ν σ : Measure ℝ} {νI : Measure I} {σJ : Measure J}
    {S : ℝ → Measure (ℝ × ℝ × ℝ)} {τ : ℝ → ℝ → ℝ → ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {η κ ε₀ c C d b ε : ℝ}


/-- The same family for recurrence and displacement. -/
theorem Displacements.star [IsFiniteMeasure σJ]
    (h : Displacements τ I Jplus Z ν σ w)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (hj : J ⊆ Jplus)
    (hν : νI.map Subtype.val = ν) (hσ : σJ.map Subtype.val = σ) (hm : σ univ = 1)
    {s : I → J → ℝ} (hs : ∀ x z y v, |displacement s x z y v| = |τ x z y v|)
    {e : ℝ} (he : 0 < e)
    (hw : ∀ ε ∈ Ioc (0:ℝ) e, Measurable (w ε) ∧ Integrable (w ε) ν ∧ ∀ x, 1 ≤ w ε x)
    {F : I → I} {T : I → ℝ}
    (hr : RecurrentWeights νI F T (Subtype.val ⁻¹' Z) (fun ε => w ε ∘ Subtype.val)) :
    ∃ U : Framework.Visits.Family F (Subtype.val ⁻¹' Z) νI,
      ∃ η C b γ : ℝ, 0 < η ∧ 0 < C ∧ 0 < b ∧ 0 < γ ∧
        F5Star s νI σJ (Subtype.val ⁻¹' Z) U.densities η C b γ := by
  obtain ⟨η,κ,ε₀,d₀,c,C,b,hη,hκ,hε,h₀,_,hC,hb,g⟩ := h.bands hm
  obtain ⟨U,hU,hu⟩ := hr.family (lt_min he hε)
  refine ⟨U,η,C,b,κ/2,hη,hC,hb,half_pos hκ,d₀,h₀,?_⟩
  intro d hd hd' hd₂
  obtain ⟨S,hS,hband⟩ := g d ⟨hd,hd'.le⟩ hd₂
  have H (ε : Ioc (0:ℝ) U.δ) := hw ε ⟨ε.property.1,
    ε.property.2.trans (hU.trans (min_le_left _ _))⟩
  have K (ε : Ioc (0:ℝ) U.δ) := hS.weighted hI hν hC (ε := ε)
    ⟨ε.property.1,ε.property.2.trans (hU.trans (min_le_right _ _))⟩
    (H ε).1 (H ε).2.1 (H ε).2.2
  have ht := hS.disk_triples hI hν
  refine ⟨diskTriples I S,⟨?_,ht.mono fun _ hx => hx.2,?_,?_,?_⟩,?_⟩
  · intro A hA
    exact (Measure.measurable_coe hA).comp
      ((diskTriples_measurable hI hS.measurable).comp measurable_subtype_coe)
  · filter_upwards [hS.disk_window hI hJ hν hσ hs hband] with x hx
    exact hx.trans (measure_mono fun _ hp => hp.1)
  · rintro _ ⟨ε,rfl⟩ E hE
    simp only [hu]
    exact (K ε E hE).1
  · rintro _ ⟨ε,rfl⟩ E hE
    simp only [hu]
    exact (K ε E hE).2
  · filter_upwards [ht,ae_on_labels hI hν hS.movements] with x hx hm'
    rw [← hx.1,(tripleLabels_embedding hI).ae_map_iff] at hm'
    filter_upwards [hm'] with p hp
    intro y v
    rw [hs,hs,Subtype.dist_eq,Real.dist_eq]
    exact ⟨hp.1.2.2 _ (hj y.property) _ (hj v.property),
      by simpa only [mul_one,tripleLabels,Prod.map] using hp.2.2.2 _ (hj y.property) _ (hj v.property)⟩

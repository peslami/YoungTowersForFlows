module

public import Flows.Anosov.Passages.TransverseFormula

/-! # Measure comparison on subrectangles -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Flow Transverse
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {b : Chart M}
    {I J T : Set ℝ} {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ}
    {H : ℝ × ℝ → ℝ} {c C : ℝ} {D : Set Coordinates}
    [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ]

omit [ChartedSpace Space M] [IsFiniteMeasure m] in
/-- Transport of box measure.
Identify the pushforward in the original time coordinate. -/
theorem transport (hb : InBox μ b m) (hd : D ⊆ b.target) (hm : MeasurableSet D) :
    ((m.prod volume).restrict D).map b.symm = μ.restrict (b.symm '' D) := by
  ext S hs
  have hc := (b.symm.continuousOn.mono hd).aemeasurable (μ := m.prod volume) hm
  have he : b '' (S ∩ b.symm '' D) = b.symm ⁻¹' S ∩ D := by
    ext p
    constructor
    · rintro ⟨q,⟨hq,⟨z,hz,rfl⟩⟩,rfl⟩
      rw [b.right_inv (hd hz)]
      exact ⟨hq,hz⟩
    rintro ⟨hp,hp'⟩
    exact ⟨b.symm p,⟨hp,mem_image_of_mem _ hp'⟩,b.right_inv (hd hp')⟩
  have h' : MeasurableSet (b.symm ⁻¹' S ∩ D) := by
    rw [← he]
    apply image_meas b _ (hs.inter (image_meas b.symm hd hm))
    rintro q ⟨_,z,hz,rfl⟩
    exact b.map_target (hd hz)
  rw [Measure.map_apply_of_aemeasurable hc hs,Measure.restrict_apply' hm,
    Measure.restrict_apply hs,← hb _ (inter_subset_right.trans hd) h']
  congr 1
  ext p
  constructor
  · rintro ⟨q,⟨hq,hq'⟩,rfl⟩
    exact ⟨hq,mem_image_of_mem _ hq'⟩
  rintro ⟨hp,z,hz,rfl⟩
  exact ⟨z,⟨hp,hz⟩,rfl⟩

/-- Bounds by product measures.
Use the upper and lower density bounds before integrating over time. -/
theorem compare (h : Density m ν σ I J H c C)
    (hi : MeasurableSet I) (hj : MeasurableSet J) (ht : MeasurableSet T) :
    let L := ((ν.restrict I).prod (σ.restrict J)).prod (volume.restrict T)
    let W := (m.prod volume).restrict ((I ×ˢ J) ×ˢ T)
    ENNReal.ofReal c • L ≤ W ∧ W ≤ ENNReal.ofReal C • L := by
  dsimp only
  rw [Measure.prod_restrict,Measure.prod_restrict]
  have aux (S : Set Coordinates) (hs : MeasurableSet S) :
      let R := S ∩ (I ×ˢ J) ×ˢ T
      ENNReal.ofReal c * ((ν.prod σ).prod volume) R ≤ (m.prod volume) R ∧
      (m.prod volume) R ≤ ENNReal.ofReal C * ((ν.prod σ).prod volume) R := by
    let R := S ∩ (I ×ˢ J) ×ˢ T
    have hr : MeasurableSet R := hs.inter ((hi.prod hj).prod ht)
    have hl : MapsTo Prod.fst R (I ×ˢ J) := fun _ hz => hz.2.1
    dsimp only
    rw [h.time hi hj hr hl,← setLIntegral_const,← setLIntegral_const]
    constructor
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hr] with z hz
      exact ENNReal.ofReal_le_ofReal (h.bounds _ (hl hz)).1
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hr] with z hz
    exact ENNReal.ofReal_le_ofReal (h.bounds _ (hl hz)).2
  constructor
  · apply Measure.le_iff.mpr
    intro S hs
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply hs,Measure.restrict_apply hs]
    exact (aux S hs).1
  apply Measure.le_iff.mpr
  intro S hs
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply hs,Measure.restrict_apply hs]
  exact (aux S hs).2


/-- Restriction of density.
Keep the same constants and density on every subrectangle. -/
theorem smaller_density {I J U V : Set ℝ} {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ}
    {H : ℝ × ℝ → ℝ} {c C : ℝ} (h : Density m ν σ I J H c C) (hu : U ⊆ I) (hv : V ⊆ J) :
    Density m ν σ U V H c C :=
  ⟨h.lower,h.upper,fun z hz => h.bounds z (prod_mono hu hv hz),
    h.integrable.mono_set (prod_mono hu hv),fun D hd R hr =>
      h.measure D (hd.trans hu) R (hr.trans hv)⟩

end Flows.Anosov.Visits

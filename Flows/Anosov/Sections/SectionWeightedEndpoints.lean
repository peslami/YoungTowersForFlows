module

public import Flows.Anosov.Sections.SectionTriples
public import Flows.Anosov.Scales.VisitsAttach
public import Flows.Anosov.Sections.SectionChains

/-! # Ordered endpoints on the closed interval -/

@[expose] public section
open Set Filter MeasureTheory Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Records
variable {I J Jplus Z : Set ℝ} {ν σ : Measure ℝ} {νI : Measure I} {σJ : Measure J}
    {S : ℝ → Measure (ℝ × ℝ × ℝ)} {τ : ℝ → ℝ → ℝ → ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {η κ ε₀ c C d b ε : ℝ}

namespace AtScale
variable (h : AtScale τ I Jplus Z ν σ w η κ ε₀ c C d S)
include h

/-- Reading the joint endpoint measure.
Integrate the triple mass against the single weight at the
starting future. -/
theorem read (hI : MeasurableSet I) (hν : νI.map Subtype.val = ν)
    (hw : Measurable (w ε)) {E : Set (ℝ × ℝ × ℝ)} (he : MeasurableSet E) :
    (displacementJoint ν Z (w ε) S).map Prod.snd E =
      ∫⁻ x in Subtype.val ⁻¹' Z, ENNReal.ofReal (w ε x) *
        diskTriples I S x (tripleLabels I ⁻¹' E) ∂νI := by
  have ha := attach_ae (ν := initialWeight ν (w ε) Z) h.measurable
    ((withDensity_absolutelyContinuous _ _).ae_le (h.triples.mono fun _ hx => hx.1))
  rw [Measure.map_apply measurable_snd he,displacementJoint,
    Measure.bind_apply (measurable_snd he) ha]
  have hm : Measurable (fun x => S x E) := (Measure.measurable_coe he).comp h.measurable
  have eq (x : ℝ) : (S x).map (Prod.mk x) (Prod.snd ⁻¹' E) = S x E := by
    rw [Measure.map_apply measurable_prodMk_left (measurable_snd he)]
    rfl
  simp_rw [eq]
  have hf := MeasurableEmbedding.subtype_coe hI
  have ht := tripleLabels_embedding hI
  unfold initialWeight
  rw [lintegral_withDensity_eq_lintegral_mul _ hw.ennreal_ofReal hm,
    ← hν,hf.restrict_map,hf.lintegral_map]
  apply lintegral_congr_ae
  filter_upwards [h.disk_triples hI hν] with x hx
  change ENNReal.ofReal (w ε x) * S x E = _
  rw [← hx.1,ht.map_apply]

end AtScale

/-- Reading the weight of a set of future labels. -/
theorem read_weight (hI : MeasurableSet I) (hν : νI.map Subtype.val = ν)
    {W : ℝ → ℝ} (hw : Integrable W ν) (hn : ∀ x, 1 ≤ W x) (E : Set I) :
    ENNReal.ofReal (∫ x in Subtype.val '' E, W x ∂ν) =
      ∫⁻ x in E, ENNReal.ofReal (W x) ∂νI := by
  have hf := MeasurableEmbedding.subtype_coe hI
  rw [ofReal_integral_eq_lintegral_ofReal hw.integrableOn
    (ae_of_all _ fun x => zero_le_one.trans (hn x)),← hν,hf.restrict_map,
    hf.lintegral_map,hf.injective.preimage_image]

/-- Removing the threshold power. -/
theorem destination_bound {P : Measure (ℝ × ℝ × ℝ)} {E : Set ℝ} {m U : ℝ}
    (h : ImageBound P E m κ C U) (hm : 1 ≤ m) (hC : 0 < C) :
    P (univ ×ˢ E ×ˢ Ici m) ≤ ENNReal.ofReal (C * m ^ (-2*(κ/2))) * ENNReal.ofReal U := by
  have hp : 0 < m := zero_lt_one.trans_le hm
  have ht := le_trans le_add_self h
  rw [show -2*(κ/2) = -κ by ring,rpow_neg hp.le,mul_comm C,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity),mul_assoc,← ENNReal.ofReal_mul hC.le]
  refine le_trans ?_ (mul_le_mul_right ht _)
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top, one_mul]

namespace AtScale
variable (h : AtScale τ I Jplus Z ν σ w η κ ε₀ c C d S)
include h

/-- Both endpoint bounds with the original weight. -/
theorem weighted (hI : MeasurableSet I) (hν : νI.map Subtype.val = ν)
    (hC : 0 < C) (hε : ε ∈ Ioc (0:ℝ) ε₀) (hw : Measurable (w ε))
    (hi : Integrable (w ε) ν) (hn : ∀ x, 1 ≤ w ε x) (E : Set I) (he : MeasurableSet E) :
    (∀ t : ℝ, 1 ≤ t →
      (∫⁻ z in Subtype.val ⁻¹' Z, ENNReal.ofReal (w ε z) *
        diskTriples I S z {p | p.1 ∈ E ∧ t ≤ (p.2.2 : ℝ)} ∂νI) ≤
        ENNReal.ofReal (C * t ^ (-2 * (κ/2))) * ∫⁻ x in E, ENNReal.ofReal (w ε x) ∂νI) ∧
    (∫⁻ z in Subtype.val ⁻¹' Z, ENNReal.ofReal (w ε z) *
        diskTriples I S z {p | p.2.1 ∈ E} ∂νI) ≤
        ENNReal.ofReal C * ∫⁻ x in E, ENNReal.ofReal (w ε x) ∂νI := by
  have hm := (MeasurableEmbedding.subtype_coe hI).measurableSet_image' he
  have images := h.images ε hε _ (image_subset_iff.mpr fun x _ => x.property) hm
  constructor
  · intro t ht
    have H := destination_bound (images t ht).1 ht hC
    rw [first_destination _ hm t, h.read hI hν hw
      (hm.prod (MeasurableSet.univ.prod measurableSet_Ici)), read_weight hI hν hi hn] at H
    simpa [preimage, tripleLabels, Subtype.val_injective.eq_iff] using H
  · have H := destination_bound (images 1 le_rfl).2 le_rfl hC
    rw [second_destination _ hm 1, ite_eq_left le_rfl, h.read hI hν hw
      (MeasurableSet.univ.prod (hm.prod MeasurableSet.univ)), read_weight hI hν hi hn] at H
    simpa [preimage, tripleLabels, Subtype.val_injective.eq_iff] using H

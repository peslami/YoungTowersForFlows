module

public import Flows.Anosov.Passages.TransverseNormalize

/-! # Normalization in the interval coordinates -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Transverse

/-- Pulling back the density along a measurable embedding
preserves its weighted image measure, even for a density defined by
its values on the image only. -/
theorem weighted_embedding {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : MeasurableEmbedding f) (ν : Measure X) (H : Y → ℝ≥0∞) :
    (ν.withDensity (H ∘ f)).map f = (ν.map f).withDensity H := by
  ext E he
  rw [Measure.map_apply hf.measurable he,withDensity_apply _ (hf.measurable he),
    withDensity_apply _ he,hf.restrict_map,hf.lintegral_map]
  rfl

variable {I J : Set ℝ} {m : Measure (ℝ × ℝ)} [IsFiniteMeasure m]
    {ν σ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {H : ℝ × ℝ → ℝ} {c C : ℝ}

/-- In the closed interval coordinates, multiply
the product by the box density divided by the disk mass. Multiplying
back by the disk mass gives exactly the original transverse measure. -/
theorem Density.interval_base (h : Density m ν σ I J H c C)
    (hi : MeasurableSet I) (hj : MeasurableSet J) (hp : m (I ×ˢ J) ≠ 0) :
    let p := m (I ×ˢ J)
    let f := Prod.map (Subtype.val : I → ℝ) (Subtype.val : J → ℝ)
    let ξ := ν.comap (Subtype.val : I → ℝ)
    let η := σ.comap (Subtype.val : J → ℝ)
    let ρ := (ξ.prod η).withDensity fun z => ENNReal.ofReal (H (f z) / p.toReal)
    MeasurePreserving f (p • ρ) (m.restrict (I ×ˢ J)) := by
  intro p f ξ η ρ
  have hf : MeasurableEmbedding f :=
    (MeasurableEmbedding.subtype_coe hi).prodMap (MeasurableEmbedding.subtype_coe hj)
  have hn : p ≠ ⊤ := measure_ne_top _ _
  have hm : (ξ.prod η).map f = (ν.prod σ).restrict (I ×ˢ J) := by
    unfold f ξ η
    rw [← Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
      map_comap_subtype_coe hi,map_comap_subtype_coe hj,Measure.prod_restrict]
  have he : p • ρ = (ξ.prod η).withDensity ((fun z => ENNReal.ofReal (H z)) ∘ f) := by
    unfold ρ
    rw [← withDensity_smul' p _ hn]
    congr 1
    funext z
    rw [Pi.smul_apply,smul_eq_mul,div_eq_inv_mul,ENNReal.ofReal_mul
      (inv_nonneg.mpr ENNReal.toReal_nonneg),ENNReal.ofReal_inv_of_pos
      (ENNReal.toReal_pos hp hn),ENNReal.ofReal_toReal hn,← mul_assoc,
      ENNReal.mul_inv_cancel hp hn,one_mul]
    rfl
  refine ⟨hf.measurable,?_⟩
  rw [he,weighted_embedding hf,hm,h.restrict hi hj,restrict_withDensity (hi.prod hj)]

/-- Both projections of the normalized interval measure
give the prescribed marginals on the real line and on the subtypes. -/
theorem interval_projections {ρ : Measure (I × J)}
    (hi : MeasurableSet I) (hj : MeasurableSet J) (hp : m (I ×ˢ J) ≠ 0)
    (hf : MeasurePreserving (Prod.map (Subtype.val : I → ℝ) (Subtype.val : J → ℝ))
      (m (I ×ˢ J) • ρ) (m.restrict (I ×ˢ J))) :
    let ξ := firstMarginal m I J I
    let η := secondMarginal m I J J
    let a := (Subtype.val : I → ℝ)
    let b := (Subtype.val : J → ℝ)
    MeasurePreserving Prod.fst ρ (ξ.comap a) ∧ MeasurePreserving Prod.snd ρ (η.comap b) ∧
    (ξ.comap a).map a = ξ ∧ (η.comap b).map b = η ∧ ρ univ = 1 := by
  intro ξ η a b
  let f := Prod.map a b
  let p := m (I ×ˢ J)
  have hn : p ≠ ⊤ := measure_ne_top _ _
  have he : ρ.map f = ENNReal.ofReal (m.real (I ×ˢ J))⁻¹ • m.restrict (I ×ˢ J) := by
    have hh : p • ρ.map f = m.restrict (I ×ˢ J) := by
      rw [← Measure.map_smul p hf.measurable.aemeasurable]
      exact hf.map_eq
    rw [measureReal_def,ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hp hn),
      ENNReal.ofReal_toReal hn,← hh,smul_smul,ENNReal.inv_mul_cancel hp hn,one_smul]
  have ha : (ρ.map Prod.fst).map a = ξ := by
    rw [Measure.map_map measurable_subtype_coe measurable_fst,
      show a ∘ Prod.fst = Prod.fst ∘ f from rfl,← Measure.map_map measurable_fst hf.measurable,
      he,Measure.map_smul _ measurable_fst.aemeasurable]
    rfl
  have hb : (ρ.map Prod.snd).map b = η := by
    rw [Measure.map_map measurable_subtype_coe measurable_snd,
      show b ∘ Prod.snd = Prod.snd ∘ f from rfl,← Measure.map_map measurable_snd hf.measurable,
      he,Measure.map_smul _ measurable_snd.aemeasurable]
    rfl
  have ha' : (ξ.comap a).map a = ξ := by
    rw [map_comap_subtype_coe hi,← ha,Measure.restrict_eq_self_of_ae_mem]
    exact ((MeasurableEmbedding.subtype_coe hi).ae_map_iff).mpr (ae_of_all _ fun x => x.property)
  have hb' : (η.comap b).map b = η := by
    rw [map_comap_subtype_coe hj,← hb,Measure.restrict_eq_self_of_ae_mem]
    exact ((MeasurableEmbedding.subtype_coe hj).ae_map_iff).mpr (ae_of_all _ fun x => x.property)
  refine ⟨⟨measurable_fst,(MeasurableEmbedding.subtype_coe hi).map_injective
    (ha.trans ha'.symm)⟩,⟨measurable_snd,(MeasurableEmbedding.subtype_coe hj).map_injective
    (hb.trans hb'.symm)⟩,ha',hb',?_⟩
  have hu := congrArg (fun μ : Measure (ℝ × ℝ) => μ univ) he
  change (ρ.map f) univ = _ at hu
  rw [Measure.map_apply (show Measurable f from hf.measurable) MeasurableSet.univ,
    preimage_univ,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,measureReal_def,
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hp hn),ENNReal.ofReal_toReal hn,
    ENNReal.inv_mul_cancel hp hn] at hu
  exact hu

end Flows.Anosov.Transverse

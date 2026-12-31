module

public import Flows.Anosov.Equilibrium.AppendixArcFormula
public import Flows.Anosov.Equilibrium.AppendixCenterLines

/-! # Change between compact label intervals and arclength -/

@[expose] public section
open Set Real MeasureTheory Function
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {p : ℝ → ℝ} {I S : Set ℝ}

/-- Inverse in arclength coordinates.
Compactness gives a topological embedding on the prescribed interval. -/
theorem label_inverse (hi : IsCompact I) (hp : ContinuousOn p I) (hj : InjOn p I) :
    ContinuousOn (invFunOn p I) (p '' I) := by
  let := isCompact_iff_compactSpace.mp hi
  have he := (continuousOn_iff_continuous_domRestrict.mp hp).isClosedEmbedding
    (fun x y h => Subtype.ext (hj x.property y.property h))
  rw [← range_domRestrict,← image_univ,he.isInducing.continuousOn_image_iff]
  exact continuous_subtype_val.continuousOn.congr
    (fun x _ => hj.leftInvOn_invFunOn x.property)

/-- Mass of a label set.
No smoothness of the coordinate or of the measure is required. -/
theorem projected_on (hi : MeasurableSet I) (hp : ContinuousOn p I) (hj : InjOn p I)
    (m : Measure ℝ) (hs : MeasurableSet S) (hz : S ⊆ I) :
    projected p I m S = m (p '' S) := by
  rw [projected,Measure.map_apply measurable_subtype_coe hs,
    (hp.measurableEmbedding hi hj).comap_apply,image_domRestrict,inter_eq_self_of_subset_left hz]

/-- Integration in arclength.
The pullback identity holds even for a density defined only on the plaque. -/
theorem projected_integral (hi : MeasurableSet I) (hp : ContinuousOn p I) (hj : InjOn p I)
    (m : Measure ℝ) (hz : S ⊆ I) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in p '' S, f x ∂m) = ∫⁻ x in S, f (p x) ∂projected p I m := by
  have he := hp.measurableEmbedding hi hj
  have h : I.domRestrict p ⁻¹' (p '' S) = Subtype.val ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y,hy,heq⟩
      change x.val ∈ S
      exact (hj (hz hy) x.property heq) ▸ hy
    exact fun hx => ⟨x,hx,rfl⟩
  have hm : p '' S ⊆ range (I.domRestrict p) := by
    rw [range_domRestrict]
    exact image_mono hz
  have hv := MeasurableEmbedding.subtype_coe hi
  rw [← Measure.restrict_restrict_of_subset hm,← he.map_comap,he.restrict_map,h,
    he.lintegral_map,projected,hv.restrict_map,hv.lintegral_map]
  rfl

end Flows.Anosov.Flow.LeafDistance

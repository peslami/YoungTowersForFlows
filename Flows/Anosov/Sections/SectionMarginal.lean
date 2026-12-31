module

public import Flows.Anosov.Sections.SectionCoordinates
public import Flows.Anosov.Sections.SectionDiskReturn

/-! # The Borel return map and its invariant marginal -/

@[expose] public section
open scoped ENNReal
open Set Filter MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}

namespace Records.PlaqueDomain
variable (Q : PlaqueDomain U) {c ρ ζ K C : ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Continuity in the two strip coordinates. -/
theorem branch_continuous (c : ℝ) (i : Q.Index) :
    Continuous ((Q.data c).inverse i) ∧ Continuous ((Q.data c).stable i) :=
  ⟨((Q.branch i).future.comp_continuous continuous_subtype_val
      (fun x => x.property)).subtype_mk _,
    ((Q.branch i).past.comp_continuous continuous_subtype_val
      (fun y => y.property)).subtype_mk _⟩

variable {Q} (H : Q.UniformReturns m c ρ ζ K C)
include H
namespace UniformReturns

/-- Closed strips. -/
theorem closed (i : Q.Index) : IsClosed (Q.strip i) := by
  obtain ⟨l,u,_,he⟩ := H.strips.interval (Q.branch i)
  unfold strip
  rw [he]
  exact isClosed_Icc.preimage continuous_subtype_val

/-- Measurability of the completed return.
On the complement of all strips use the identity. -/
theorem measurable : Measurable Q.next := by
  let _ : Countable Q.Index := H.strips.countable.to_subtype
  let _ : CompactSpace Q.origins.I := isCompact_iff_compactSpace.mp Q.first
  intro S hS
  have h : Q.next ⁻¹' S = (S \ ⋃ i, Q.strip i) ∪ ⋃ i, (Q.data c).inverse i '' S := by
    ext x
    by_cases hx : x ∈ ⋃ i, Q.strip i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      constructor
      · intro h
        exact Or.inr (mem_iUnion.mpr ⟨i,Q.next x,h,H.left i x hi⟩)
      rintro (h|h)
      · exact (h.2 hx).elim
      obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp h
      rwa [mem_preimage,H.right]
    have hn : ¬ ∃ w, ∃ j, (Q.data 0).inverse j w = x := by
      rintro ⟨w,j,rfl⟩
      apply hx
      refine mem_iUnion.mpr ⟨j,?_⟩
      rw [← Q.inverse_range 0 j]
      exact ⟨w,rfl⟩
    have he : Q.next x = x := by rw [next,dite_eq_right hn]
    constructor
    · rw [mem_preimage,he]
      exact fun hs => Or.inl ⟨hs,hx⟩
    rintro (h|h)
    · rw [mem_preimage,he]
      exact h.1
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp h
    rwa [mem_preimage,H.right]
  rw [h]
  refine (hS.diff (MeasurableSet.iUnion fun i => (H.closed i).measurableSet)).union
    (MeasurableSet.iUnion fun i => ?_)
  exact ((Q.branch_continuous c i).1.measurableEmbedding
    (show Function.LeftInverse Q.next ((Q.data c).inverse i) from H.right i).injective
    ).measurableSet_image.mpr hS

end UniformReturns
omit H
variable (Q)

/-- Projection to the future.
The default value only specifies the extension outside the rectangle. -/
def project (w : ℝ × ℝ) : Q.origins.I := by
  classical
  exact if h : w.1 ∈ Q.origins.I then ⟨w.1,h⟩ else ⟨_,Q.origins.ha⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- Projection on the rectangle. -/
theorem project_eq (w : ℝ × ℝ) (h : w.1 ∈ Q.origins.I) :
    Q.project w = ⟨w.1,h⟩ := by rw [project,dite_eq_left h]

omit [MeasurableSpace M] [BorelSpace M] in
/-- Borel projection. -/
theorem project_measurable : Measurable Q.project := by
  classical
  let D : Set (ℝ × ℝ) := Prod.fst ⁻¹' Q.origins.I
  have he : Subtype.val ∘ Q.project = D.piecewise Prod.fst (fun _ => Q.origins.a) := by
    ext w
    by_cases hw : w.1 ∈ Q.origins.I
    · rw [Function.comp_apply,Q.project_eq w hw,piecewise_eq_of_mem _ _ _ (show w ∈ D from hw)]
    rw [Function.comp_apply,project,dite_eq_right hw,
      piecewise_eq_of_notMem _ _ _ (show w ∉ D from hw)]
  apply (MeasurableEmbedding.subtype_coe Q.first.measurableSet).measurable_comp_iff.mp
  rw [he]
  exact measurable_fst.piecewise (Q.first.measurableSet.preimage measurable_fst) measurable_const

/-- Normalized marginal. -/
def marginal (m : Measure (ℝ × ℝ)) : Measure Q.origins.I :=
  (m (Q.origins.I ×ˢ Q.origins.J))⁻¹ • (m.restrict (Q.origins.I ×ˢ Q.origins.J)).map Q.project

omit [MeasurableSpace M] [BorelSpace M] in
/-- Mass of the future coordinate. -/
theorem mass [IsFiniteMeasure m] (hp : m (Q.origins.I ×ˢ Q.origins.J) ≠ 0) :
    Q.marginal m univ = 1 := by
  rw [marginal,smul_apply,Measure.map_apply Q.project_measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel hp (measure_ne_top _ _)

variable {Q}
namespace UniformReturns
include H

/-- Coverage before normalization. -/
theorem cover_disk :
    ∀ᵐ w ∂m.restrict (Q.origins.I ×ˢ Q.origins.J), Q.project w ∈ ⋃ i, Q.strip i := by
  have ha := ae_of_ae_map measurable_fst.aemeasurable H.strips.cover
  filter_upwards [ha,ae_restrict_mem (Q.first.prod Q.second).measurableSet] with w hw hw'
  obtain ⟨S,hs,hx⟩ := mem_sUnion.mp hw
  rw [Q.project_eq w hw'.1]
  exact mem_iUnion.mpr ⟨⟨S,hs⟩,hx⟩

/-- Coverage for the normalized marginal. -/
theorem cover : ∀ᵐ x ∂Q.marginal m, x ∈ ⋃ i, Q.strip i := by
  let _ : Countable Q.Index := H.strips.countable.to_subtype
  apply Measure.ae_smul_measure
  exact (ae_map_iff Q.project_measurable.aemeasurable
    (MeasurableSet.iUnion fun i => (H.closed i).measurableSet)).mpr H.cover_disk

/-- Return in the disk coordinates. -/
theorem disk_label (R : A.DiskReturn U.b (Q.origins.I ×ˢ Q.origins.J))
    (i : Q.Index) (x : Q.origins.I) (hx : x ∈ Q.strip i) (y : Q.origins.J) :
    R.label (x,y) = ((Q.next x).val,((Q.data c).stable i y).val) := by
  rw [← Q.inverse_range c i] at hx
  obtain ⟨z,rfl⟩ := hx
  rw [H.right]
  obtain ⟨s,hs,he⟩ := (Q.branch i).returns z z.property y y.property
  obtain ⟨hw,ht,he'⟩ := R.visits _ (R.covers _ ⟨((Q.data c).inverse i z).property,
    y.property⟩ s hs.1 hs.2.1)
  rw [ht.unique hs] at he'
  exact congrArg Prod.fst (U.b.symm.injOn (Q.origins.target _ hw)
    (Q.origins.target _ ⟨z.property,((Q.data c).stable i y).property⟩) (he'.symm.trans he))

/-- The horizontal factor. -/
theorem factor (R : A.DiskReturn U.b (Q.origins.I ×ˢ Q.origins.J)) :
    Q.next ∘ Q.project =ᵐ[m.restrict (Q.origins.I ×ˢ Q.origins.J)] Q.project ∘ R.label := by
  filter_upwards [H.cover_disk,ae_restrict_mem (Q.first.prod Q.second).measurableSet]
    with w hw hw'
  obtain ⟨i,hi⟩ := mem_iUnion.mp hw
  rw [Q.project_eq w hw'.1] at hi
  have he := H.disk_label R i _ hi ⟨w.2,hw'.2⟩
  change R.label w = _ at he
  rw [Function.comp_apply,Function.comp_apply,Q.project_eq w hw'.1,he]
  exact (Q.project_eq ((Q.next ⟨w.1,hw'.1⟩).val,((Q.data c).stable i ⟨w.2,hw'.2⟩).val) (Q.next ⟨w.1,hw'.1⟩).property).symm

omit H [MeasurableSpace M] [BorelSpace M] in
/-- The tube excludes short returns. -/
theorem tube (Q : PlaqueDomain U) :
    A.Excludes (disk U.b '' (Q.origins.I ×ˢ Q.origins.J)) U.r := by
  rintro _ ⟨w,hw,rfl⟩ s hs ⟨z,hz,he⟩
  have hd : (w,s) ∈ U.b.target := by
    apply U.outer
    rw [Metric.mem_closedBall,Prod.dist_eq]
    refine max_le (Metric.mem_closedBall.mp (Q.pair_labels hw.1 hw.2)) ?_
    change dist s (0:ℝ) ≤ _
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1.le]
    linarith [hs.2,U.pos]
  have he' := U.b.symm.injOn (Q.origins.target _ hz) hd
    (he.trans (U.adapted.2.2.2.1 _ _ hd).symm)
  exact hs.1.ne (congrArg Prod.snd he')

/-- Invariance of the normalized marginal. -/
theorem invariant [IsFiniteMeasure m] (hi : Transverse.InBox μ U.b m)
    (hv : ∀ t, MeasurePreserving (A.act t) μ μ) :
    MeasurePreserving Q.next (Q.marginal m) (Q.marginal m) := by
  have hd := Q.first.prod Q.second
  obtain ⟨R⟩ := disk_return hd Q.origins.target U.pos (tube Q)
  have hr := (R.preserves hi hv hd (fun _ hw => Q.pair_labels hw.1 hw.2)).2
  apply MeasurePreserving.smul_measure
  refine ⟨H.measurable,?_⟩
  rw [Measure.map_map H.measurable Q.project_measurable,Measure.map_congr (H.factor R),
    ← Measure.map_map Q.project_measurable R.labels,hr.map_eq]

end UniformReturns
end Records.PlaqueDomain
end Flows.Anosov

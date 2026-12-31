module

public import Flows.Anosov.Sections.SectionMarginal
public import Flows.Anosov.Sections.SectionReturnCoordinates
public import Flows.Anosov.Sections.SectionIntervalData
public import Flows.Framework.Suspension.RectangleStructure

/-! # The invariant rectangle law for a first-return section -/

@[expose] public section
open scoped ENNReal
open Set Filter MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}

namespace Records.PlaqueDomain
variable (Q : PlaqueDomain U) {c ρ ζ K C : ℝ}

variable {Q} (H : Q.UniformReturns m c ρ ζ K C)
    {β : ℝ} (B : IntervalData m Q.origins.I Q.origins.J β)
namespace UniformReturns
include H

/-- Disjoint future intervals. -/
theorem disjoint {i j : Q.Index} (hne : i ≠ j) : Disjoint (Q.strip i) (Q.strip j) :=
  Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp (H.strips.disjoint i.property j.property
      (fun e => hne (Subtype.ext e))) hx hy

omit H [MeasurableSpace M] [BorelSpace M] in
/-- Injectivity on the disk return domain. -/
theorem disk_injective (R : A.DiskReturn U.b (Q.origins.I ×ˢ Q.origins.J)) :
    InjOn R.label R.domain := by
  apply first_inj (A := A) (d := disk U.b) (u := R.time)
    (S := disk U.b '' (Q.origins.I ×ˢ Q.origins.J))
  · intro x hx y hy he
    exact congrArg Prod.fst (U.b.symm.injOn (Q.origins.target _ (R.inside hx))
      (Q.origins.target _ (R.inside hy)) he)
  exact fun z hz => ⟨mem_image_of_mem _ (R.inside hz),(R.visits _ hz).2⟩

/-- Disjoint past images.
At a common arrival future, injectivity of the section return
identifies the two departures. -/
theorem separate {i j : Q.Index} (hne : i ≠ j) :
    Disjoint (range ((Q.data c).stable i)) (range ((Q.data c).stable j)) := by
  obtain ⟨R⟩ := disk_return (Q.first.prod Q.second) Q.origins.target U.pos (tube Q)
  have hinj := disk_injective (Q := Q) R
  let z : Q.origins.I := ⟨_,Q.origins.ha⟩
  have hs (k : Q.Index) : (Q.data c).inverse k z ∈ Q.strip k := by
    rw [← Q.inverse_range c k]
    exact ⟨z,rfl⟩
  have hd (k : Q.Index) (y : Q.origins.J) :
      (((Q.data c).inverse k z).val,y.val) ∈ R.domain := by
    obtain ⟨s,ht,_⟩ := (Q.branch k).returns z z.property y y.property
    exact R.covers _ ⟨((Q.data c).inverse k z).property,y.property⟩ _ ht.1 ht.2.1
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  have hxy := hinj (hd i x) (hd j y) (by
    rw [H.disk_label R i _ (hs i) x,H.disk_label R j _ (hs j) y,H.right,H.right,he])
  have he' : (Q.data c).inverse i z = (Q.data c).inverse j z :=
    Subtype.ext (congrArg Prod.fst hxy)
  exact Set.disjoint_left.mp (H.disjoint hne) (hs i) (he'.symm ▸ hs j)

omit H [MeasurableSpace M] [BorelSpace M] in
/-- The first marginal in interval coordinates. -/
theorem marginal_eq : B.ξ = Q.marginal m := by
  have h₀ := (ENNReal.toReal_pos_iff.mp B.pos).1.ne'
  have h₁ := (ENNReal.toReal_pos_iff.mp B.pos).2.ne
  let f := Prod.map (Subtype.val : Q.origins.I → ℝ) (Subtype.val : Q.origins.J → ℝ)
  have he : Q.project ∘ f = Prod.fst := funext fun x => Q.project_eq (f x) x.1.property
  rw [marginal,← B.embed.map_eq,Measure.map_map Q.project_measurable B.embed.measurable]
  change _ = _ • Measure.map (Q.project ∘ f) _
  rw [he,Measure.map_smul _ measurable_fst.aemeasurable,B.fst.map_eq,
    smul_smul,ENNReal.inv_mul_cancel h₀ h₁,one_smul]

/-- Positive mass of every closed strip. -/
theorem strip_pos (i : Q.Index) : B.ξ (Q.strip i) ≠ 0 := by
  obtain ⟨l,u,hlu,e⟩ := H.strips.interval (Q.branch i)
  obtain ⟨_,_,_,_,_,_,_,_,hp⟩ := B.bounds
  have hs : i.val ⊆ Q.origins.I := by
    rw [← (Q.branch i).image]
    rintro _ ⟨z,hz,rfl⟩
    exact interior_subset ((Q.branch i).inside hz)
  have hi : (interior i.val).Nonempty := by rw [e,interior_Icc]; exact nonempty_Ioo.mpr hlu
  have hl := (hp i.val i.val (e.symm ▸ ordConnected_Icc) (e.symm ▸ ordConnected_Icc)
    Subset.rfl hs hi).1
  have he := B.first.measure_preimage
    (show MeasurableSet i.val by rw [e]; exact measurableSet_Icc).nullMeasurableSet
  rw [strip,he]
  exact (ENNReal.toReal_pos_iff.mp hl).1.ne'

/-- The rectangle law.
The full-measure domain of the section return is used for injectivity.
The measurable extension outside it has no effect on the law. -/
theorem rectangle [IsFiniteMeasure m] (hi : Transverse.InBox μ U.b m)
    (hv : ∀ t, MeasurePreserving (A.act t) μ μ) (hβ : 0 < β) :
    ∃ G, RectangleLaw (Q.data c) Q.next Q.strip G B.ξ B.η B.ρ
      (fun z => B.W (z.1,z.2) / m.real (Q.origins.I ×ˢ Q.origins.J)) := by
  obtain ⟨_,_,hm,⟨a,ha,hl⟩,_⟩ := B.positive hβ
  have hd := Q.first.prod Q.second
  obtain ⟨R⟩ := disk_return hd Q.origins.target U.pos (tube Q)
  have hinj := disk_injective (Q := Q) R
  obtain ⟨hr,hp⟩ := R.preserves hi hv hd (fun _ hw => Q.pair_labels hw.1 hw.2)
  let f := Prod.map (Subtype.val : Q.origins.I → ℝ) (Subtype.val : Q.origins.J → ℝ)
  have hf : MeasurableEmbedding f := (MeasurableEmbedding.subtype_coe Q.first.measurableSet
    ).prodMap (MeasurableEmbedding.subtype_coe Q.second.measurableSet)
  obtain ⟨G,hG,he,_⟩ := R.coordinates ⟨_,Q.origins.ha⟩ ⟨_,Q.origins.hd⟩
  obtain ⟨h₀,h₁⟩ := ENNReal.toReal_pos_iff.mp B.pos
  obtain ⟨hGP,hD⟩ := lift_return hf B.embed h₀.ne' h₁.ne hp hr hG he
  refine ⟨G,B.fst,B.snd,B.density,hm,fun p => ha.trans_le (hl p),
    fun i => (H.closed i).measurableSet,?_,H.strip_pos B,
    fun _ _ h => (H.disjoint h).aedisjoint,fun _ _ h => (H.separate h).aedisjoint,
    H.measurable,fun i => (Q.branch_continuous c i).2.measurable,
    fun i => (Q.branch_continuous c i).1.measurable,?_,H.right,H.left,?_,hGP,
    f ⁻¹' R.domain,hD,?_⟩
  · rw [marginal_eq B]
    exact H.cover
  · intro i x
    rw [← Q.inverse_range c i]
    exact ⟨x,rfl⟩
  · intro i
    filter_upwards [hD] with p h hp
    exact hf.injective ((he p h).trans (H.disk_label R i p.1 hp p.2))
  intro x hx y hy e
  exact hf.injective (hinj hx hy ((he x hx).symm.trans ((congrArg f e).trans (he y hy))))

end UniformReturns
end Records.PlaqueDomain
end Flows.Anosov

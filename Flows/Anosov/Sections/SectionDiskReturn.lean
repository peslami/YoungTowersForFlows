module

public import Flows.Anosov.Sections.SectionVisitMass

/-! # First return to the transverse disk -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {m : Measure (ℝ × ℝ)}
    {D : Set (ℝ × ℝ)} {T : ℝ} {U : Passage.Box A}

/-- The time and label of the first disk return,
with total Borel extensions and the actual domain of the return. -/
structure DiskReturn (A : Flow M) (b : Chart M) (D : Set (ℝ × ℝ)) where
  time : ℝ × ℝ → ℝ
  label : ℝ × ℝ → ℝ × ℝ
  domain : Set (ℝ × ℝ)
  times : Measurable time
  labels : Measurable label
  borel : MeasurableSet domain
  inside : domain ⊆ D
  visits : ∀ z ∈ domain, label z ∈ D ∧
    A.FirstPositive (disk b '' D) (disk b z) (time z) ∧
    A.act (time z) (disk b z) = disk b (label z)
  covers : ∀ z ∈ D, ∀ s > 0, A.act s (disk b z) ∈ disk b '' D → z ∈ domain

/-- Construct both coordinate functions from the
least hitting time. Only compactness and a positive gap are needed. -/
theorem disk_return {b : Chart M} (hd : IsCompact D)
    (hu : ∀ z ∈ D, (z,(0:ℝ)) ∈ b.target) (hT : 0 < T)
    (hg : A.Excludes (disk b '' D) T) : Nonempty (DiskReturn A b D) := by
  classical
  let S := disk b '' D
  have hc : ContinuousOn (disk b) D :=
    b.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const) hu
  have hs : IsClosed S := (hd.image_of_continuousOn hc).isClosed
  let f := D.piecewise (disk b) (fun _ => disk b 0)
  have hf : Measurable f := hc.measurable_piecewise continuousOn_const hd.measurableSet
  have he (z) (hz : z ∈ D) : f z = disk b z := by simp [f,hz]
  let g := b.source.piecewise (fun q => (b q).1) (fun _ => 0)
  have hm : Measurable g :=
    b.continuousOn.fst.measurable_piecewise continuousOn_const b.open_source.measurableSet
  let t := A.afterTime S T ∘ f
  let F := fun z => g (A.act (t z) (f z))
  let P := D ∩ f ⁻¹' A.reaches S T
  refine ⟨⟨t,F,P,(A.afterTime_measurable hs T).comp hf,hm.comp ((A.after_map hs T).comp hf),
    hd.measurableSet.inter (hf (A.reaches_measurable hs T)),inter_subset_left,?_,?_⟩⟩
  · intro z hz
    have hp : f z ∈ S := ⟨z,hz.1,(he z hz.1).symm⟩
    have ht : A.FirstPositive S (f z) (t z) := (hg.afterTime hs hT hp).2.1 hz.2
    obtain ⟨w,hw,hw'⟩ := ht.2.1
    have he' : F z = w := by
      unfold F
      rw [← hw']
      have hb : disk b w ∈ b.source := b.map_target (hu w hw)
      unfold g
      rw [piecewise_eq_of_mem _ _ _ hb]
      exact congrArg Prod.fst (b.right_inv (hu w hw))
    rw [he',← he z hz.1]
    exact ⟨hw,ht,hw'.symm⟩
  intro z hz s hs' he'
  refine ⟨hz,?_⟩
  change f z ∈ A.reaches S T
  rw [he z hz]
  exact (hg.afterTime hs hT (mem_image_of_mem _ hz)).1.mpr ⟨s,hs',he'⟩

/-- The first return preserves the full restricted
measure and has a measurable domain of full mass. -/
theorem DiskReturn.preserves [IsFiniteMeasure μ] [IsFiniteMeasure m]
    (R : DiskReturn A U.b D) (hi : InBox μ U.b m)
    (hv : ∀ t, MeasurePreserving (A.act t) μ μ) (hd : IsCompact D)
    (hs : D ⊆ closedBall (0:ℝ × ℝ) (2*U.r)) :
    (∀ᵐ z ∂m.restrict D, z ∈ R.domain) ∧
    MeasurePreserving R.label (m.restrict D) (m.restrict D) := by
  have hu : D ×ˢ Icc (0:ℝ) U.r ⊆ U.b.target := by
    rintro ⟨z,s⟩ ⟨hz,ha⟩
    apply U.outer
    rw [mem_closedBall,Prod.dist_eq]
    refine max_le (hs hz) ?_
    change dist s (0:ℝ) ≤ 2*U.r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ha.1]
    linarith [ha.2,U.pos]
  have hf : ∀ᵐ z ∂m.restrict D, z ∈ R.domain := by
    filter_upwards [ae_restrict_mem hd.measurableSet,ae_reaches U.adapted hi hv hd U.pos hu 1]
      with z hz hh
    obtain ⟨s,hs',ht⟩ := hh.1
    exact R.covers z hz s (zero_lt_one.trans_le hs') ht
  exact ⟨hf,first_preserving U hi hv R.labels R.times hs R.borel R.inside hf R.visits⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- Reversing a first visit recovers its time and both
starting labels, at every point of the forward domain. -/
theorem DiskReturn.recover {b : Chart M} (R : DiskReturn A b D)
    (E : DiskReturn A.backward b D) (hu : ∀ z ∈ D, (z,(0:ℝ)) ∈ b.target)
    {z : ℝ × ℝ} (hz : z ∈ R.domain) :
    R.label z ∈ E.domain ∧ E.time (R.label z) = R.time z ∧ E.label (R.label z) = z := by
  have h₀ := R.inside hz
  obtain ⟨hx,ht,he⟩ := R.visits z hz
  have h₁ := (first_reverse (mem_image_of_mem _ h₀) (mem_image_of_mem _ hx) he).mp ht
  have hy := E.covers _ hx (R.time z) ht.1 h₁.2.1
  obtain ⟨hw,hs,hs'⟩ := E.visits _ hy
  have hq := hs.unique h₁
  refine ⟨hy,hq,?_⟩
  rw [hq,backward_act,← he,A.add,neg_add_cancel,A.zero] at hs'
  exact congrArg Prod.fst (b.symm.injOn (hu _ hw) (hu z h₀) hs'.symm)

/-- A measurable left inverse of a measure preserving map
preserves the measure and is a right inverse almost everywhere. -/
theorem preserves_inverse {X : Type} [MeasurableSpace X] [MeasurableEq X] {ν : Measure X}
    {F G : X → X} (hf : MeasurePreserving F ν ν) (hg : Measurable G)
    (hi : ∀ᵐ x ∂ν, G (F x) = x) :
    MeasurePreserving G ν ν ∧ ∀ᵐ x ∂ν, F (G x) = x := by
  constructor
  · refine ⟨hg,?_⟩
    calc
      ν.map G = (ν.map F).map G := by rw [hf.map_eq]
      _ = ν.map (G ∘ F) := Measure.map_map hg hf.measurable
      _ = ν.map id := Measure.map_congr hi
      _ = ν := Measure.map_id
  have he : ∀ᵐ x ∂ν.map F, F (G x) = x := by
    apply (ae_map_iff hf.measurable.aemeasurable ?_).mpr
    · filter_upwards [hi] with x hx using congrArg F hx
    exact measurableSet_eq_fun (hf.measurable.comp hg) measurable_id
  rwa [hf.map_eq] at he

/-- On the compact rectangle the two first returns
preserve transverse measure and are inverse almost everywhere. -/
theorem disk_automorphism [IsFiniteMeasure μ] [IsFiniteMeasure m]
    (hi : InBox μ U.b m) (hv : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hd : IsCompact D) (hs : D ⊆ closedBall (0:ℝ × ℝ) (2*U.r))
    (hT : 0 < T) (hg : A.Excludes (disk U.b '' D) T) :
    ∃ (R : DiskReturn A U.b D) (E : DiskReturn A.backward U.b D),
      let ν := m.restrict D
      MeasurePreserving R.label ν ν ∧ MeasurePreserving E.label ν ν ∧
      ∀ᵐ z ∂ν, z ∈ R.domain ∧ z ∈ E.domain ∧
        E.label (R.label z) = z ∧ R.label (E.label z) = z := by
  have hu (z) (hz : z ∈ D) : (z,(0:ℝ)) ∈ U.b.target := by
    apply U.outer
    rw [mem_closedBall,Prod.dist_eq]
    refine max_le (hs hz) ?_
    change dist (0:ℝ) 0 ≤ _
    rw [dist_self]
    linarith [U.pos]
  obtain ⟨R⟩ := disk_return hd hu hT hg
  obtain ⟨E⟩ := disk_return hd hu hT hg.reverse
  obtain ⟨ha,hp⟩ := R.preserves hi hv hd hs
  have h₁ := ha.mono fun _ hz => (R.recover E hu hz).2.2
  obtain ⟨hq,h₂⟩ := preserves_inverse hp E.labels h₁
  have he : ∀ᵐ z ∂m.restrict D, z ∈ E.domain := by
    have hh : ∀ᵐ z ∂(m.restrict D).map R.label, z ∈ E.domain :=
      (ae_map_iff R.labels.aemeasurable E.borel).mpr (ha.mono fun _ hz => (R.recover E hu hz).1)
    rwa [hp.map_eq] at hh
  exact ⟨R,E,hp,hq,ha.and (he.and (h₁.and h₂))⟩


end Flows.Anosov.Flow

module

public import Flows.Anosov.Equilibrium.AppendixPatchAgreement

/-! # Gluing compatible finite measures -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {ι : Type} {μ ν : Measure M} {W : Set M}

/-- Agreement from local restrictions.
Take a countable subcover and compare the measures on disjoint Borel pieces. -/
theorem local_agreement [SecondCountableTopology M] (hw : MeasurableSet W)
    (h : ∀ x ∈ W, ∃ V ∈ 𝓝 x, ∀ S ⊆ W ∩ V, MeasurableSet S → μ S = ν S) :
    μ W = ν W := by
  classical
  rcases W.eq_empty_or_nonempty with rfl|hn
  · simp
  let := hn.to_subtype
  choose V hv g using fun x : W => h x x.property
  have hs : W ⊆ ⋃ x : W, interior (V x) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hv ⟨x,hx⟩)⟩
  obtain ⟨e,he⟩ := (IsLindelof.of_coe (s := W)).indexed_countable_subcover
    _ (fun _ => isOpen_interior) hs
  let U := fun n => W ∩ interior (V (e n))
  have hm (n) : MeasurableSet (disjointed U n) :=
    MeasurableSet.disjointed (fun _ => hw.inter isOpen_interior.measurableSet) n
  have hi : (⋃ n, disjointed U n) = W := by
    rw [iUnion_disjointed]
    unfold U
    rw [← inter_iUnion,inter_eq_self_of_subset_left he]
  have ht (ξ : Measure M) : ξ W = ∑' n, ξ (disjointed U n) := by
    rw [← measure_iUnion (disjoint_disjointed _) hm,hi]
  rw [ht μ,ht ν]
  exact tsum_congr fun n => g (e n) _ ((disjointed_subset U n).trans
    (inter_subset_inter_right W interior_subset)) (hm n)

/-- Agreement on a finite union.
Maintain the equality with every member of the original cover. -/
theorem glue_union (U : ι → Set M) (m : ι → Measure M)
    (ho : ∀ i, IsOpen (U i)) (hm : ∀ i, IsFiniteMeasure (m i))
    (h : ∀ i j, ∀ Z ⊆ U i ∩ U j, MeasurableSet Z → m i Z = m j Z) (t : Finset ι) :
    ∃ Λ : Measure M, IsFiniteMeasure Λ ∧
      ∀ j, ∀ Z ⊆ U j, Z ⊆ ⋃ i ∈ t, U i → MeasurableSet Z → Λ Z = m j Z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0,inferInstance,?_⟩
    intro j Z _ hz _
    have : Z = ∅ := by simpa using hz
    simp [this]
  | @insert i t _ ih =>
    obtain ⟨Λ,hΛ,he⟩ := ih
    have hp := (ho i).measurableSet
    have := hm i
    refine ⟨(m i).restrict (U i) + Λ.restrict (U i)ᶜ,inferInstance,?_⟩
    intro j Z hj hz hZ
    have ha : Z \ U i ⊆ ⋃ k ∈ t, U k := by
      intro x hx
      simpa [hx.2] using hz hx.1
    rw [add_apply,Measure.restrict_apply hZ,Measure.restrict_apply hZ,
      h i j (Z ∩ U i) (fun _ hx => ⟨hx.2,hj hx.1⟩) (hZ.inter hp),
      ← sdiff_eq,he j (Z \ U i) (sdiff_subset.trans hj) ha (hZ.diff hp)]
    exact measure_inter_add_sdiff _ hp

/-- Gluing over the whole compact space.
The resulting measure agrees even with patches outside the chosen finite subcover. -/
theorem glue_cover [CompactSpace M] (U : ι → Set M) (m : ι → Measure M)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) (hm : ∀ i, IsFiniteMeasure (m i))
    (h : ∀ i j, ∀ Z ⊆ U i ∩ U j, MeasurableSet Z → m i Z = m j Z) :
    ∃ Λ : Measure M, IsFiniteMeasure Λ ∧
      ∀ j, ∀ Z ⊆ U j, MeasurableSet Z → Λ Z = m j Z := by
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U ho (fun x _ => mem_iUnion.mpr (hc x))
  obtain ⟨Λ,hΛ,he⟩ := glue_union U m ho hm h t
  exact ⟨Λ,hΛ,fun j Z hz => he j Z hz (fun x _ => ht (mem_univ x))⟩

end Flows.Anosov.Equilibrium

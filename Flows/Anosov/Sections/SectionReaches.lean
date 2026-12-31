module

public import Flows.Anosov.Sections.SectionReturnGap

/-! # Measurability of first visits to a closed section -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {R : Set M} {p : M} {T t : ℝ}

/-- First time in a closed section at or after a cutoff.
The infimum of the empty set in the real line is zero. -/
def afterTime (A : Flow M) (R : Set M) (T : ℝ) (p : M) :=
  sInf {s | T ≤ s ∧ A.act s p ∈ R}

/-- Domain of visits after the cutoff. -/
def reaches (A : Flow M) (R : Set M) (T : ℝ) :=
  {p | ∃ s : ℝ, T ≤ s ∧ A.act s p ∈ R}

/-- Reaching a closed section within a compact time interval
is a closed condition on the initial point. -/
theorem closed_window (A : Flow M) (hc : IsClosed R) (T t : ℝ) :
    IsClosed {p | ∃ s ∈ Icc T t, A.act s p ∈ R} := by
  let F : M × Icc T t → M := fun z => A.act z.2 z.1
  have h : Continuous F :=
    A.joint.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  have he : {p | ∃ s ∈ Icc T t, A.act s p ∈ R} = Prod.fst '' (F ⁻¹' R) := by
    ext p
    constructor
    · rintro ⟨s,hs,hp⟩
      exact ⟨(p,⟨s,hs⟩),hp,rfl⟩
    rintro ⟨⟨p,⟨s,hs⟩⟩,hp,rfl⟩
    exact ⟨s,hs,hp⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hc.preimage h)

variable [MeasurableSpace M] [BorelSpace M]

/-- The entire domain of the first time is Borel. -/
theorem reaches_measurable (A : Flow M) (hc : IsClosed R) (T : ℝ) :
    MeasurableSet (A.reaches R T) := by
  have he : A.reaches R T = ⋃ n : ℕ, {p | ∃ s ∈ Icc T (n:ℝ), A.act s p ∈ R} := by
    ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨s,hs,hp⟩
      obtain ⟨n,hn⟩ := exists_nat_gt s
      exact ⟨n,s,⟨hs,hn.le⟩,hp⟩
    rintro ⟨n,s,hs,hp⟩
    exact ⟨s,hs.1,hp⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => (A.closed_window hc T n).measurableSet

omit [MeasurableSpace M] [BorelSpace M] in
/-- On the domain of visits the infimum is attained. -/
theorem least_afterTime (hc : IsClosed R) (hp : p ∈ A.reaches R T) :
    IsLeast {s | T ≤ s ∧ A.act s p ∈ R} (A.afterTime R T p) := by
  have h : Continuous (fun s => A.act s p) :=
    A.joint.comp (continuous_id.prodMk continuous_const)
  have hs : IsClosed {s | T ≤ s ∧ A.act s p ∈ R} :=
    isClosed_Ici.inter (hc.preimage h)
  have hb : BddBelow {s | T ≤ s ∧ A.act s p ∈ R} := ⟨T,fun _ hs => hs.1⟩
  exact ⟨hs.csInf_mem hp hb,fun _ hx => csInf_le hb hx⟩

/-- Measurability of the time, extended by zero. -/
theorem afterTime_measurable (A : Flow M) (hc : IsClosed R) (T : ℝ) :
    Measurable (A.afterTime R T) := by
  apply measurable_of_Iic
  intro t
  have he : A.afterTime R T ⁻¹' Iic t =
      {p | ∃ s ∈ Icc T t, A.act s p ∈ R} ∪
      ((A.reaches R T)ᶜ ∩ {p : M | (0:ℝ) ≤ t}) := by
    ext p
    by_cases hp : p ∈ A.reaches R T
    · have h := least_afterTime hc hp
      constructor
      · exact fun ht => Or.inl ⟨_,⟨h.1.1,ht⟩,h.1.2⟩
      rintro (⟨s,hs,hs'⟩|⟨h',_⟩)
      · exact (h.2 (show s ∈ _ from ⟨hs.1,hs'⟩)).trans hs.2
      exact (h' hp).elim
    have h₀ : {s | T ≤ s ∧ A.act s p ∈ R} = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun s hs => hp ⟨s,hs⟩
    rw [mem_preimage,afterTime,h₀,Real.sInf_empty,mem_Iic]
    constructor
    · exact fun ht => Or.inr ⟨hp,ht⟩
    rintro (⟨s,hs,hs'⟩|⟨_,ht⟩)
    · exact (hp ⟨s,hs.1,hs'⟩).elim
    exact ht
  rw [he]
  exact (A.closed_window hc T t).measurableSet.union
    ((A.reaches_measurable hc T).compl.inter (MeasurableSet.const _))

omit [MeasurableSpace M] [BorelSpace M] in
/-- On an isolated section the cutoff reads the first
positive visit if one exists and returns zero otherwise. -/
theorem Excludes.afterTime (h : A.Excludes R T) (hc : IsClosed R)
    (hT : 0 < T) (hp : p ∈ R) :
    (p ∈ A.reaches R T ↔ ∃ s : ℝ, 0 < s ∧ A.act s p ∈ R) ∧
    (p ∈ A.reaches R T → A.FirstPositive R p (A.afterTime R T p)) ∧
    (p ∉ A.reaches R T → A.afterTime R T p = 0) := by
  have hl (s : ℝ) (hs : 0 < s) (hr : A.act s p ∈ R) : T < s :=
    lt_of_not_ge fun hd => h p hp s ⟨hs,hd⟩ hr
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨s,hs,hr⟩
    exact ⟨s,hT.trans_le hs,hr⟩
  · rintro ⟨s,hs,hr⟩
    exact ⟨s,(hl s hs hr).le,hr⟩
  · intro hr
    have hh := least_afterTime hc hr
    refine ⟨hT.trans_le hh.1.1,hh.1.2,?_⟩
    exact fun s hs hm => hs.2.not_ge (hh.2 (show s ∈ _ from ⟨(hl s hs.1 hm).le,hm⟩))
  intro hr
  have he : {s | T ≤ s ∧ A.act s p ∈ R} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun s hs => hr ⟨s,hs⟩
  rw [Flow.afterTime,he,Real.sInf_empty]

/-- The ambient map defined by this visit time is Borel
on the entire space, including the set without a visit. -/
theorem after_map (A : Flow M) (hc : IsClosed R) (T : ℝ) :
    Measurable (fun p => A.act (A.afterTime R T p) p) := by
  let _ := A.compact
  exact A.joint.measurable.comp ((A.afterTime_measurable hc T).prodMk measurable_id)

end Flows.Anosov.Flow

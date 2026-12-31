module

public import Flows.Anosov.Scales.ScalesCenteredPassage
public import Flows.Anosov.Visits.VisitsInvariant

/-! # Visits at arbitrarily late times -/

@[expose] public section
open Set Filter MeasureTheory Metric
noncomputable section
namespace Flows.Anosov.Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Late visits.
Require every nonempty open set to be visited after any prescribed time. -/
def Late (A : Flow M) (x : M) :=
  ∀ U : Set M, IsOpen U → U.Nonempty → ∀ T : ℝ, ∃ t ≥ T, A.act t x ∈ U

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ]

/-- One open set.
Apply ergodicity to the forward visiting set. -/
theorem visit_open (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Visits.Ergodic A μ) {U : Set M} (hu : IsOpen U) (hn : U.Nonempty)
    (T : ℝ) : ∀ᵐ x ∂μ, ∃ t ≥ T, A.act t x ∈ U := by
  let S := {x | ∃ t ≥ T, A.act t x ∈ U}
  have ho : IsOpen S := by
    rw [show S = ⋃ t ≥ T, A.act t ⁻¹' U by ext; simp [S]]
    exact isOpen_iUnion fun t => isOpen_iUnion fun _ => hu.preimage (A.spatial t).continuous
  have hp : S.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨A.act (-T) x,T,le_rfl,by rwa [A.add,add_neg_cancel,A.zero]⟩
  have hs : ∀ t, ∀ᵐ x ∂μ, A.act t x ∈ S ↔ x ∈ S := by
    intro t
    have hm := ho.measurableSet
    have hm' := hm.preimage (ht t).measurable
    have hv := (ht t).measure_preimage hm.nullMeasurableSet
    suffices A.act t ⁻¹' S =ᵐ[μ] S from eventuallyEqSet_iff.mp this
    rcases le_total 0 t with h|h
    · refine ae_eq_of_subset_of_measure_ge ?_ hv.ge hm'.nullMeasurableSet (measure_ne_top _ _)
      rintro x ⟨s,hs,hx⟩
      exact ⟨s+t,hs.trans (le_add_of_nonneg_right h),by rwa [← A.add]⟩
    refine (ae_eq_of_subset_of_measure_ge ?_ hv.le hm.nullMeasurableSet
      (measure_ne_top _ _)).symm
    rintro x ⟨s,hs,hx⟩
    exact ⟨s-t,by linarith,by rwa [A.add,sub_add_cancel]⟩
  exact mem_ae_iff.mpr ((he S ho.measurableSet.nullMeasurableSet hs).resolve_left
    (ho.measure_pos μ hp).ne')

/-- Simultaneous late visits.
Use a countable basis for all open sets. -/
theorem late_ae (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Visits.Ergodic A μ) : ∀ᵐ x ∂μ, Late A x := by
  let := A.compact
  obtain ⟨B,hB,h₀,hb⟩ := TopologicalSpace.exists_countable_basis M
  have hh : ∀ᵐ x ∂μ, ∀ V ∈ B, ∀ n : ℕ, ∃ t ≥ (n:ℝ), A.act t x ∈ V := by
    apply (ae_ball_iff hB).mpr
    intro V hV
    have hn : V.Nonempty := nonempty_iff_ne_empty.mpr fun h => h₀ (h ▸ hV)
    exact ae_all_iff.mpr fun n => visit_open ht he (hb.isOpen hV) hn n
  filter_upwards [hh] with x hx U hu hn T
  obtain ⟨y,hy⟩ := hn
  obtain ⟨V,hV,_,hs⟩ := hb.exists_subset_of_mem_open hy hu
  obtain ⟨n,hN⟩ := exists_nat_ge T
  obtain ⟨t,ht,h⟩ := hx V hV n
  exact ⟨t,hN.trans ht,hs h⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- Finite window.
Use compactness to cover all targets by visits within one finite time range. -/
theorem Late.window {x : M} (hx : Late A x) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ H ≥ T, ∀ p : M, ∃ t ∈ Icc T H, dist (A.act t x) p < ε := by
  let := A.compact
  let U := fun t : Ici T => ball (A.act t.val x) ε
  have h : (univ : Set M) ⊆ ⋃ t, U t := by
    intro p _
    obtain ⟨t,ht,hp⟩ := hx (ball p ε) isOpen_ball ⟨p,mem_ball_self hε⟩ T
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,mem_ball.mpr (by rw [dist_comm]; exact hp)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_ball) h
  obtain ⟨v,hv,_⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image s Subtype.val ⟨v,hv⟩
  refine ⟨w.val,w.property,fun p => ?_⟩
  obtain ⟨t,ht,hp⟩ := mem_iUnion₂.mp (hs (mem_univ p))
  exact ⟨t.val,⟨t.property,hw _ ht⟩,by rw [dist_comm]; exact hp⟩

end Flows.Anosov.Scales

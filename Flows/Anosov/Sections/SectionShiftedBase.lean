module

public import Flows.Anosov.Sections.SectionSuspensionMass
public import Flows.Anosov.Sections.SectionTower
public import Flows.Anosov.Sections.SectionVisitTube

/-! # The suspension over the shifted section -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {m : Measure (ℝ × ℝ)}
    {D : Set (ℝ × ℝ)} {U : Passage.Box A} {T L : ℝ}

/-- Discarding a null set of labels does not change the
measure of a suspension with an unbounded roof. -/
theorem tower_restrict {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {P Q : Set X} (hs : Q ⊆ P)
    (ha : ∀ᵐ x ∂ν.restrict P, x ∈ Q) {τ : X → ℝ} (ht : Measurable τ) :
    (ν.prod volume).restrict (tower Q τ) = (ν.prod volume).restrict (tower P τ) := by
  have hh : ν.restrict P = ν.restrict Q := by
    rw [← Measure.restrict_restrict_of_subset hs, Measure.restrict_eq_self_of_ae_mem ha]
  have he (S : Set X) :
      (ν.prod volume).restrict (tower S τ) =
      ((ν.restrict S).prod volume).restrict (tower univ τ) := by
    rw [Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict (tower_measurable
      MeasurableSet.univ ht)]
    congr 1
    ext z
    simp [tower,and_comm]
  rw [he Q,he P,hh]

/-- On the shifted section the actual return with
the corrected elapsed time realizes the flow with its given measure.
Here the transverse measure has its original mass. -/
theorem DiskReturn.suspension [IsFiniteMeasure μ] [IsFiniteMeasure m]
    (R : DiskReturn A U.b D) (hi : InBox μ U.b m)
    (hv : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ)
    (hd : IsCompact D) (hs : D ⊆ closedBall (0:ℝ × ℝ) (2*U.r)) (hn : m D ≠ 0)
    (h : A.Excludes (disk U.b '' D) T) {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (ho : ∀ i ∈ D, ∀ j ∈ D, g i - g j ≤ L) (hl : L < T) :
    let τ := fun z => R.time z + g (R.label z) - g z
    let ν := (m.prod volume).restrict (tower D τ)
    ∃ (F : Coordinates → M) (G : M → Coordinates),
      (∀ z : Coordinates, z.1 ∈ D → F z = A.act z.2 (A.act (g z.1) (disk U.b z.1))) ∧
      MeasurePreserving F ν μ ∧ MeasurePreserving G μ ν ∧
      G ∘ F =ᵐ[ν] id ∧ F ∘ G =ᵐ[μ] id := by
  classical
  let _ := A.compact
  intro τ ν
  obtain ⟨ha,hp⟩ := R.preserves hi hv hd hs
  obtain ⟨Q,hq,hm,hf,hr⟩ := forward_domain hp R.borel ha
  have hD := hq.trans R.inside
  have hQ : m Q ≠ 0 := by
    have e : m.restrict Q = m.restrict D := by
      rw [← Measure.restrict_restrict_of_subset hD,Measure.restrict_eq_self_of_ae_mem hf]
    simpa only [Measure.restrict_apply_univ] using
      (show (m.restrict Q) univ ≠ 0 by rw [e,Measure.restrict_apply_univ]; exact hn)
  have hu (z) (hz : z ∈ D) : (z,(0:ℝ)) ∈ U.b.target := by
    apply U.outer
    rw [mem_closedBall,Prod.dist_eq]
    refine max_le (hs hz) ?_
    change dist (0:ℝ) 0 ≤ _
    rw [dist_self]
    linarith [U.pos]
  have hj : InjOn (disk U.b) D :=
    fun x hx y hy e => congrArg Prod.fst (U.b.symm.injOn (hu x hx) (hu y hy) e)
  let d := fun z => A.act (g z) (disk U.b z)
  have ht : Measurable τ := (R.times.add (hg.comp R.labels)).sub hg
  have hs' (z) (hz : z ∈ Q) :
      T - L < τ z ∧ A.FirstPositive (d '' D) (d z) (τ z) := by
    obtain ⟨hw,hw',hw''⟩ := R.visits z (hq hz)
    exact FirstPositive.shift h hj ho hl.le (hD hz) hw hw' hw''
  have he' (z) (hz : z ∈ Q) : A.act (τ z) (d z) = d (R.label z) := by
    unfold τ d
    rw [A.add,sub_add_cancel,add_comm,← A.add,(R.visits z (hq hz)).2.2]
  have hc : ContinuousOn (disk U.b) D :=
    U.b.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const) hu
  let f := D.piecewise (disk U.b) (fun _ => disk U.b 0)
  have hfm : Measurable f := hc.measurable_piecewise continuousOn_const hd.measurableSet
  let F := fun z : Coordinates => A.act z.2 (A.act (g z.1) (f z.1))
  have hF : Measurable F := A.joint.measurable.comp (measurable_snd.prodMk
    ((A.joint.measurable.comp (hg.prodMk hfm)).comp measurable_fst))
  have hF' (z : Coordinates) (hz : z.1 ∈ D) : F z = A.act z.2 (d z.1) := by
    simp [F,d,f,hz]
  have hh (z) (hz : z ∈ tower Q τ) : F z = A.act z.2 (d z.1) := hF' z (hD hz.1)
  have hJ : InjOn F (tower Q τ) := by
    have h₁ : InjOn d Q := (h.shift_injective hj ho hl.le).mono hD
    exact (roof_inj h₁ (fun z hz => ⟨mem_image_of_mem d (hD hz),(hs' z hz).2⟩)).congr
      (fun z hz => (hh z hz).symm)
  have hM (S) (hS : S ⊆ tower Q τ) (hb : MeasurableSet S) :
      (m.prod volume) S = μ (F '' S) :=
    shifted_disk_mass hi hv hb (fun z hz => hs (hD (hS hz).1)) hg hF (hJ.mono hS)
      (fun z hz => hh z (hS hz))
  have hT := tower_measurable hm ht
  have hfull := tower_full hv he hm ht hQ (sub_pos.mpr hl)
    (fun z hz => (hs' z hz).1.le) hr he' hF hJ hh (hM _ Subset.rfl hT)
  have hI := realization_inverse hT hF hJ hfull hM
  rw [tower_restrict hD hf ht] at hI
  obtain ⟨h₁,G,h₂⟩ := hI
  exact ⟨F,G,hF',h₁,h₂⟩

end Flows.Anosov.Flow

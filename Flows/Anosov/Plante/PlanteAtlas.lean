module

public import Flows.Anosov.Plante.PlanteClock

/-! # A finite atlas of local clocks -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Flow.Plante
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {t s : ℝ} {u : ℝ × ℝ}


/-- Atlas of clocks.
Choose connected open patches whose closures lie inside the primitive charts. -/
structure ClockAtlas (A : Flow M) (ι : Type) where
  box : ι → A.Potential
  U : ι → Set M
  openU : ∀ i, IsOpen (U i)
  connected : ∀ i, IsConnected (U i)
  inner : ∀ i, closure (U i) ⊆ (box i).chart.source
  covers : ∀ p, ∃ i, p ∈ U i

/-- Connected neighborhood.
Shrink a metric neighborhood further in local coordinates. -/
theorem patch (F : A.Potential) (hp : p ∈ F.chart.source) :
    ∃ U : Set M, IsOpen U ∧ IsConnected U ∧ closure U ⊆ F.chart.source ∧ p ∈ U := by
  let b := F.chart
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (b.open_source.mem_nhds hp)
  have h₀ : b.symm (b p) ∈ ball p r := by rw [b.left_inv hp]; exact mem_ball_self hr
  obtain ⟨e,he,h⟩ := Metric.mem_nhds_iff.mp (inter_mem (b.open_target.mem_nhds (b.map_source hp))
    ((b.symm.continuousAt (b.map_source hp)) (isOpen_ball.mem_nhds h₀)))
  have ht : ball (b p) e ⊆ b.target := fun _ hx => (h hx).1
  refine ⟨b.symm '' ball (b p) e,(b.isOpen_symm_image_iff_of_subset_target ht).mpr isOpen_ball,
    ((convex_ball _ _).isConnected ⟨_,mem_ball_self he⟩).image _ (b.symm.continuousOn.mono ht),?_,
    ⟨_,mem_ball_self he,b.left_inv hp⟩⟩
  refine (closure_minimal ?_ isClosed_closedBall).trans hs
  rintro _ ⟨q,hq,rfl⟩
  exact ball_subset_closedBall (h hq).2

/-- Finite atlas from joint integrability.
Use primitive charts and extract a finite subcover. -/
theorem clock_atlas (hj : A.JointlyIntegrable) :
    ∃ ι : Type, Finite ι ∧ Nonempty (ClockAtlas A ι) := by
  let := A.compact
  have h (p : M) : ∃ F : A.Potential, p ∈ F.chart.source := by
    obtain ⟨b,hb,hp⟩ := A.hasBoxes p
    obtain ⟨F,hF⟩ := hb.potential hj.no_circuit
    exact ⟨F,by rwa [F.source,hF]⟩
  choose F hp using h
  choose U ho hc hs hU using fun x => patch (F x) (hp x)
  obtain ⟨s,hs'⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun p _ => mem_iUnion.mpr ⟨p,hU p⟩)
  refine ⟨↥s,inferInstance,⟨fun i => F i,fun i => U i,fun i => ho i,fun i => hc i,fun i => hs i,
    fun p => ?_⟩⟩
  obtain ⟨q,hq,hp⟩ := mem_iUnion₂.mp (hs' (mem_univ p))
  exact ⟨⟨q,hq⟩,hp⟩


variable {ι : Type} (F : ClockAtlas A ι)

/-- Chart membership.
Each patch lies in the source of the given chart. -/
theorem ClockAtlas.source {i : ι} (hp : p ∈ F.U i) : p ∈ (F.box i).chart.source :=
  F.inner _ (subset_closure hp)

/-- Clock transition.
Subtract the initial clock reading from the final reading at the same point. -/
def ClockAtlas.jump (i j : ι) (x : M) := (F.box j).clock x - (F.box i).clock x

/-- Finitely many transitions.
Use local constancy on the compact intersection of the two closures. -/
theorem ClockAtlas.finite_jumps (i j : ι) : (F.jump i j '' (F.U i ∩ F.U j)).Finite := by
  let := A.compact
  let V := closure (F.U i) ∩ closure (F.U j)
  have hc : IsCompact V := (isClosed_closure.inter isClosed_closure).isCompact
  let : CompactSpace V := isCompact_iff_compactSpace.mp hc
  have hl : IsLocallyConstant (fun x : V => F.jump i j x) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    exact continuous_subtype_val.continuousAt.eventually ((F.box i).clock_difference (F.box j)
      (F.inner i x.property.1) (F.inner j x.property.2))
  apply hl.range_finite.subset
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨⟨p,subset_closure hp.1,subset_closure hp.2⟩,rfl⟩



end Flows.Anosov.Flow.Plante

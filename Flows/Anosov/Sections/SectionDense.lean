module

public import Flows.Anosov.Sections.SectionDisk
public import Flows.Anosov.Visits.VisitsInvariant
public import Flows.Anosov.Passages.PassageBoxes
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Topology.DiscreteSubset

/-! # Nonperiodic centers on a full set -/

@[expose] public section
open Set Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {x : M}

/-- Finitely many visits to the transverse disk.
Successive visits must be separated by at least the box
radius. The visit times in a compact time interval form a closed set. -/
theorem finite_hits (U : Passage.Box A) (x : M) (a b : ℝ) :
    (Icc a b ∩ (fun s : ℝ => A.act s x) ⁻¹' diskSquare U.b U.r).Finite := by
  have hc : Continuous (fun s : ℝ => A.act s x) :=
    A.joint.comp (continuous_id.prodMk continuous_const)
  have hd : IsCompact (diskSquare U.b U.r) := by
    apply (isCompact_closedBall _ _).image_of_continuousOn
    apply U.b.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
    intro z hz
    apply U.outer
    change dist (z,(0:ℝ)) 0 ≤ _
    rw [Prod.dist_eq]
    exact max_le hz (by simp [U.pos.le])
  apply (isCompact_Icc.inter_right (hd.isClosed.preimage hc)).finite
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_
  intro t ht
  refine ⟨ball t U.r,isOpen_ball,Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨mem_ball_self U.pos,ht⟩)⟩
  intro s hs
  change s = t
  by_contra h
  have h₁ := disk_exclusion U.adapted U.outer _ ht.2 (s-t) (sub_ne_zero.mpr h)
    ((show |s-t| < U.r by simpa only [mem_ball,Real.dist_eq] using hs.1).le.trans
      (by linarith [U.pos]))
  rw [A.add,sub_add_cancel] at h₁
  exact h₁ hs.2.2

/-- A dense orbit cannot be periodic.
A compact periodic orbit that is dense covers the manifold.
Its intersections with one transverse disk would then have to
represent every first coordinate of a nondegenerate interval. -/
theorem dense_nonperiodic (h : DenseRange (fun s : ℝ => A.act s x)) :
    ∀ t, 0 < t → A.act t x ≠ x := by
  intro t ht he
  obtain ⟨U,_,_⟩ := Passage.Box.around A x
  let f := fun s : ℝ => A.act s x
  have hc : Continuous f := A.joint.comp (continuous_id.prodMk continuous_const)
  have hp : Function.Periodic f t := by
    intro s
    exact (A.add s t x).symm.trans (congrArg (A.act s) he)
  have hall (q : M) : q ∈ f '' Icc 0 (0+t) := by
    have hd : q ∈ closure (range f) := h q
    rwa [← hp.image_Icc ht 0,(isCompact_Icc.image hc).isClosed.closure_eq] at hd
  refine (Ioo_infinite U.pos) (((finite_hits U x 0 (0+t)).image
    (fun s => (U.b (f s)).1.1)).subset ?_)
  intro u hu
  have hz : (u,(0:ℝ)) ∈ closedBall (0:ℝ × ℝ) (2*U.r) := by
    rw [mem_closedBall,Prod.dist_eq]
    simp only [Prod.fst_zero,Prod.snd_zero,dist_self,Real.dist_eq,sub_zero,abs_of_pos hu.1]
    exact max_le (by linarith [hu.2,U.pos]) (by linarith [U.pos])
  have hz' : ((u,(0:ℝ)),(0:ℝ)) ∈ U.b.target := by
    apply U.outer
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le hz (by simp [U.pos.le])
  obtain ⟨s,hs,hs'⟩ := hall (disk U.b (u,0))
  refine ⟨s,⟨hs,⟨_,hz,hs'.symm⟩⟩,?_⟩
  change (U.b (f s)).1.1 = u
  rw [hs',disk,U.b.right_inv hz']

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [Measure.IsOpenPosMeasure μ]

/-- Dense orbits on a full set.
The saturation of each nonempty basis element is open, invariant
and has positive measure. Intersect the resulting countable
family of full sets. -/
theorem ae_dense (he : Visits.Ergodic A μ) :
    ∀ᵐ x ∂μ, DenseRange (fun s : ℝ => A.act s x) := by
  let := A.compact
  obtain ⟨B,hB,he',hb⟩ := TopologicalSpace.exists_countable_basis M
  let := hB.to_subtype
  let U := fun b : B => ⋃ t : ℝ, A.act t ⁻¹' b.val
  have hu (b : B) : ∀ᵐ x ∂μ, x ∈ U b := by
    have ho : IsOpen (U b) :=
      isOpen_iUnion fun t => (hb.isOpen b.property).preimage (A.spatial t).continuous
    have hn : b.val.Nonempty := nonempty_iff_ne_empty.mpr fun h => he' (h ▸ b.property)
    obtain ⟨p,hp⟩ := hn
    have hU : (U b).Nonempty := ⟨p,mem_iUnion.mpr ⟨0,show A.act 0 p ∈ b.val by rwa [A.zero]⟩⟩
    refine ae_iff.mpr ((he _ ho.measurableSet.nullMeasurableSet ?_).resolve_left
      (ho.measure_ne_zero μ hU))
    intro t
    filter_upwards with x
    constructor
    · intro h
      obtain ⟨s,hs⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨s+t,show A.act (s+t) x ∈ b.val from A.add s t x ▸ hs⟩
    intro h
    obtain ⟨s,hs⟩ := mem_iUnion.mp h
    refine mem_iUnion.mpr ⟨s-t,show A.act (s-t) (A.act t x) ∈ b.val from ?_⟩
    rw [A.add,sub_add_cancel]
    exact hs
  filter_upwards [ae_all_iff.mpr hu] with x hx
  refine dense_iff_inter_open.mpr fun V hV hV' => ?_
  obtain ⟨y,hy⟩ := hV'
  obtain ⟨b,hb',_,hsub⟩ := hb.exists_subset_of_mem_open hy hV
  obtain ⟨t,ht⟩ := mem_iUnion.mp (hx ⟨b,hb'⟩)
  exact ⟨A.act t x,hsub ht,t,rfl⟩

/-- Nonperiodic centers on a full set. -/
theorem ae_nonperiodic (he : Visits.Ergodic A μ) :
    ∀ᵐ x ∂μ, ∀ t, 0 < t → A.act t x ≠ x :=
  (ae_dense he).mono fun _ hx => dense_nonperiodic hx

end Flows.Anosov.Scales

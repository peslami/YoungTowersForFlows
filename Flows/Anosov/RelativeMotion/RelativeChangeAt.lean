module

public import Flows.Anosov.RelativeMotion.RelativeDiskChange

/-! # Changing disks at a common point -/

@[expose] public section
open Set Metric Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Visits Flows.Anosov.Flow Passage Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M} {U W : Passage.Box A} {V : Volume M}
    {B : MeasuredBox μ U} {C : MeasuredBox μ W} {D : SignedDisk V B} {E : SignedDisk V C}
    {a b c d : ℝ}
    {p : M}
    {x u v w z r : ℝ} {f : ℝ → ℝ}

/-- Interval with fixed sign.
Choose a domain with both image endpoints in the second interval. -/
theorem change_interval (hx : x ∈ Ioo u v) (hy : f x ∈ Ioo w z)
    (hn : deriv f x ≠ 0) (hr : 0 < r) (hd : ∀ s ∈ ball x r, ContDiffAt ℝ 1 f s) :
    ∃ a b, x ∈ Ioo a b ∧ Icc a b ⊆ Icc u v ∧ Icc a b ⊆ ball x r ∧
      SideOrder f (Icc a b) (Real.sign (deriv f x)) ∧
      ContinuousOn f (Icc a b) ∧ MapsTo f (Icc a b) (Icc w z) := by
  have hf := hd x (mem_ball_self hr)
  obtain ⟨δ,hδ,h⟩ := side_order hf hn
  have hm := inter_mem (isOpen_Ioo.mem_nhds hx) (inter_mem (ball_mem_nhds x hr)
    (inter_mem (ball_mem_nhds x hδ) (hf.continuousAt (isOpen_Ioo.mem_nhds hy))))
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp hm
  obtain ⟨a,b,hab,ha,_⟩ := around_label hr isOpen_ball (mem_ball_self hs)
  have h' := ha.trans hs'
  have hi : Icc a b ⊆ ball x δ := fun _ ht => (h' ht).2.2.1
  refine ⟨a,b,hab,fun _ ht => Ioo_subset_Icc_self (h' ht).1,
    fun _ ht => (h' ht).2.1,?_,fun _ ht =>
      (hd _ (h' ht).2.1).continuousAt.continuousWithinAt,
    fun _ ht => Ioo_subset_Icc_self (h' ht).2.2.2⟩
  exact h.imp (fun e => ⟨e.1,e.2.mono hi⟩) (fun e => ⟨e.1,e.2.mono hi⟩)

omit [MeasurableSpace M] in
/-- Admissible radius.
Keep a common flight inside both cores. -/
theorem change_radius (hu : p ∈ U.core) (hw : p ∈ W.core) :
    ∃ r > 0, Projects U W (U.b p).2 (U.b p).1 r ∧
      ∀ z ∈ ball (((U.b p).1,(0:ℝ)):Coordinates) r,
        U.b.symm z ∈ U.core ∧ A.act (U.b p).2 (U.b.symm z) ∈ W.core := by
  let z : Coordinates := ((U.b p).1,0)
  have hz : z ∈ ball (0:Coordinates) U.r := by
    have hp : U.b p ∈ ball (0:Coordinates) U.r := hu.2
    simp only [mem_ball,Prod.dist_eq,max_lt_iff] at hp ⊢
    exact ⟨hp.1,by simpa [z] using U.pos⟩
  have hc : Continuous (A.act (U.b p).2) := (A.spatial _).continuous
  have hs := U.b.symm.isOpen_inter_preimage (W.open_core.preimage hc)
  have he : z ∈ U.b.target ∩ U.b.symm ⁻¹' (A.act (U.b p).2 ⁻¹' W.core) := by
    refine ⟨U.outer (closedBall_subset_closedBall (by linarith [U.pos] : U.r ≤ 2*U.r)
      (ball_subset_closedBall hz)),?_⟩
    change A.act (U.b p).2 (disk U.b (U.b p).1) ∈ W.core
    have h₀ : A.act (U.b p).2 (disk U.b (U.b p).1) = p :=
      (U.adapted.2.2.2.1 (U.b p).1 (U.b p).2 (U.b.map_source hu.1)).symm.trans (U.b.left_inv hu.1)
    rwa [h₀]
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ((isOpen_ball.inter hs).mem_nhds ⟨hz,he⟩)
  refine ⟨r,hr,fun t ht => ⟨(h ht).2.1,?_⟩,?_⟩
  · have hv : A.act (U.b p).2 (U.b.symm t) ∈ W.core := (h ht).2.2
    exact hv.1
  intro t ht
  refine ⟨⟨U.b.map_target (h ht).2.1,?_⟩,(h ht).2.2⟩
  change U.b (U.b.symm t) ∈ ball 0 U.r
  rw [U.b.right_inv (h ht).2.1]
  exact (h ht).1

/-- Local change of disks.
Identify both labels on a neighborhood of the common point. -/
theorem change_at (hv : Reference A V) (hu : p ∈ U.core) (hw : p ∈ W.core)
    (hd : (U.b p).1 ∈ Ioo D.u D.v ×ˢ Ioo D.w D.z)
    (he : (W.b p).1 ∈ Ioo E.u E.v ×ˢ Ioo E.w E.z) :
    ∃ H : DiskChange D E, (U.b p).1 ∈ Ioo H.a H.b ×ˢ Ioo H.c H.d ∧
      ∀ᶠ z in 𝓝 (U.b p), (W.b (U.b.symm z)).1 = Prod.map H.f H.g z.1 := by
  let T := (U.b p).2
  let u := (U.b p).1
  let f := firstMap A U.b W.b T (u,0)
  let g := secondMap A U.b W.b T (u,0)
  obtain ⟨r,hr,h,h'⟩ := change_radius hu hw
  have hz : ((U.b p).1,(U.b p).2 - T) ∈ ball (u,0) r := by
    rw [show (U.b p).2 - T = 0 from sub_self _]
    exact mem_ball_self hr
  have hf : ∀ᶠ z in 𝓝 (U.b p), (W.b (U.b.symm z)).1 = Prod.map f g z.1 := by
    have hc : Continuous (fun z : Coordinates => (z.1,z.2-T)) := by fun_prop
    filter_upwards [U.b.open_target.mem_nhds (U.b.map_source hu.1),
      hc.continuousAt (isOpen_ball.mem_nhds hz)] with z ht hz' using read_shift h ht hz'
  have h₀ := hf.self_of_nhds
  rw [U.b.left_inv hu.1] at h₀
  rw [h₀] at he
  obtain ⟨ha,hb,hs⟩ := read_sign hv hu hw h hr
  obtain ⟨a,b,hab,hi,hI,hf₀,hcf,hmf⟩ :=
    change_interval (f := f) hd.1 he.1 ha hr
      (fun _ ht => (h.regular ht (mem_ball_self hr)).1)
  obtain ⟨c,d,hcd,hj,hJ,hg₀,hcg,hmg⟩ :=
    change_interval (f := g) hd.2 he.2 hb hr
      (fun _ ht => (h.regular (mem_ball_self hr) ht).2)
  refine ⟨⟨a,b,c,d,hab.1.trans hab.2,hcd.1.trans hcd.2,hi,hj,
    f,g,_,_,hf₀,hg₀,hcf,hcg,hmf,hmg,hs,T,?_,?_⟩,⟨hab,hcd⟩,hf⟩
  · intro z hz'
    have ht : (z,(0:ℝ)) ∈ ball (u,0) r := at_zero (p := u) (hI hz'.1) (hJ hz'.2)
    obtain ⟨hU,hW⟩ := h' _ ht
    exact ⟨U.inner_outer (U.core_inner hU),U.b.right_inv (h ht).1,
      W.inner_outer (W.core_inner hW),h.read ht⟩
  intro x hx y hy z hz' t ht
  exact h.transport (hI hx) (hI hy) (hJ hz') (hJ ht)

end Flows.Anosov.Relative

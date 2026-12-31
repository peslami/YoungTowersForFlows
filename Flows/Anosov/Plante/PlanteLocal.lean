module

public import Flows.Anosov.Plante.PlanteComponent

/-! # Projecting a neighborhood to the section -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} (G : F.Integral) {p : M} {t s : ℝ} {i j k : ι}
variable {x : G.level 0}

/-- Time shift to the section.
Use the difference of corrected readings in the chosen patch. -/
def shift (x : G.level 0) (i : ι) (q : M) := G.time q (G.f i x.val-G.f i q)

/-- Continuity of the shift.
Apply continuity of the inverse time. -/
theorem shift_continuous (x : G.level 0) (hp : p ∈ F.U i) : ContinuousAt (G.shift x i) p :=
  G.time_continuous.continuousAt.comp
    (f := fun q => (q,G.f i x.val-G.f i q))
    (continuousAt_id.prodMk (continuousAt_const.sub (G.smooth i p hp).continuousAt))

/-- Arrival at the integer level.
Track the level with the corrected reading. -/
theorem shift_mem (hi : x.val ∈ F.U i) (hp : p ∈ F.U i) :
    A.act (G.shift x i p) p ∈ G.level 0 := by
  obtain ⟨n,hn⟩ := (G.level_iff hi).mp x.property
  have h : p ∈ G.level (G.f i p-G.f i x.val) :=
    (G.level_iff hp).mpr ⟨n,by rw [← hn]; ring⟩
  have he := (G.follows p (G.shift x i p) _).mpr h
  unfold shift at he ⊢
  rw [G.time_spec,sub_add_sub_cancel,sub_self] at he
  exact he

open scoped Classical in
/-- Projection to the section.
Use the time shift on the patch and a fixed reference point elsewhere. -/
def project (hi : x.val ∈ F.U i) (q : M) : G.level 0 :=
  if h : q ∈ F.U i then ⟨A.act (G.shift x i q) q,G.shift_mem hi h⟩ else x

/-- Projection formula.
Evaluate the projection on the chosen patch. -/
theorem project_eq (hi : x.val ∈ F.U i) (hp : p ∈ F.U i) :
    (G.project hi p).val = A.act (G.shift x i p) p := by rw [project,dite_eq_left hp]

/-- Fixed reference point.
The time shift vanishes there. -/
theorem project_self (hi : x.val ∈ F.U i) : G.project hi x.val = x := by
  apply Subtype.ext
  rw [G.project_eq hi hi,shift,sub_self,G.time_zero,A.zero]

/-- Continuity of the projection.
Restrict to a neighborhood inside the patch. -/
theorem project_continuous (hi : x.val ∈ F.U i) (hp : p ∈ F.U i) :
    ContinuousAt (G.project hi) p := by
  rw [ContinuousAt,tendsto_subtype_rng]
  change ContinuousAt (fun y => (G.project hi y).val) p
  apply (A.joint.continuousAt.comp (f := fun y => (G.shift x i y,y))
    ((G.shift_continuous x hp).prodMk continuousAt_id)).congr
  filter_upwards [(F.openU i).mem_nhds hp] with q hq
  exact (G.project_eq hi hq).symm

/-- Image component.
The connected patch projects into the component of the reference point. -/
theorem project_component (hi : x.val ∈ F.U i) (hp : p ∈ F.U i) :
    G.project hi p ∈ connectedComponent x := by
  have hc := (F.connected i).image (G.project hi)
    (fun _ h => (G.project_continuous hi h).continuousWithinAt)
  exact hc.subset_connectedComponent ⟨_,hi,G.project_self hi⟩ ⟨_,hp,rfl⟩

/-- Passage between projections.
Correct the passage time by the difference of endpoint shifts. -/
theorem project_passage (hi : x.val ∈ F.U i) (hp : p ∈ F.U i) (ht : A.act t p ∈ F.U i) :
    ∃ n : ℤ, G.moveInt n (G.project hi p) = G.project hi (A.act t p) ∧
      G.time (G.project hi p).val n = t + G.shift x i (A.act t p) - G.shift x i p := by
  let u := t + G.shift x i (A.act t p) - G.shift x i p
  have he : A.act u (G.project hi p).val = (G.project hi (A.act t p)).val := by
    rw [G.project_eq hi hp,G.project_eq hi ht,A.add,A.add]
    unfold u
    rw [sub_add_cancel,add_comm]
  obtain ⟨n,hn⟩ := (G.return_iff (G.project hi p).property u).mp
    (he.symm ▸ (G.project hi (A.act t p)).property)
  have ha : G.time (G.project hi p).val n = u :=
    (G.elapsed_strict _).injective ((G.time_spec _ _).trans hn.symm)
  refine ⟨n,Subtype.ext ?_,ha⟩
  change A.act _ _ = _
  rwa [ha]

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral

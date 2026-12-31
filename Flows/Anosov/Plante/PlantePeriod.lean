module

public import Flows.Anosov.Plante.PlanteAtlas

/-! # Transitions and the group of periods -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Flow.Plante.ClockAtlas
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    (F : ClockAtlas A ι) {p : M} {t s : ℝ} {i j k : ι}

/-- Chain of transitions.
Record the sum of the clock displacements along a finite chain. -/
inductive Walk : ι → ι → ℝ → Prop where
  | refl (i : ι) : Walk i i 0
  | edge {i j : ι} {x : M} (hi : x ∈ F.U i) (hj : x ∈ F.U j) :
      Walk i j (F.jump i j x)
  | join {i j k : ι} {s t : ℝ} (h : Walk i j s) (g : Walk j k t) :
      Walk i k (s+t)
  | reverse {i j : ι} {s : ℝ} (h : Walk i j s) : Walk j i (-s)

/-- Period group.
Take displacements of closed chains based at a given patch. -/
def periods (i : ι) : AddSubgroup ℝ where
  carrier := {t | F.Walk i i t}
  zero_mem' := Walk.refl i
  add_mem' h₁ h₂ := Walk.join h₁ h₂
  neg_mem' h := Walk.reverse h

/-- Reading an orbit segment.
Subtract its elapsed time from the difference of endpoint readings. -/
def reads (i : ι) (p : M) (t : ℝ) : Prop :=
  ∀ j, A.act t p ∈ F.U j →
    F.Walk i j ((F.box j).clock (A.act t p) - (F.box i).clock p - t)

/-- Choice of final chart.
A single terminal chart suffices by adding one transition. -/
theorem reads_at (h : A.act t p ∈ F.U j) :
    F.reads i p t ↔ F.Walk i j ((F.box j).clock (A.act t p) - (F.box i).clock p - t) := by
  refine ⟨fun g => g j h,fun g k hk => ?_⟩
  have he := g.join (Walk.edge h hk)
  unfold jump at he
  convert he using 1
  ring

/-- Local constancy along the orbit.
The unit speed identity cancels the additional elapsed time. -/
theorem reads_locally (i : ι) (p : M) : IsLocallyConstant (F.reads i p) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  obtain ⟨j,hj⟩ := F.covers (A.act t p)
  have hc : ContinuousAt (fun s => A.act s p) t :=
    (A.trajectories p t).mdifferentiableAt.continuousAt
  have hd : Tendsto (fun s : ℝ => (A.act t p,s-t)) (𝓝 t) (𝓝 (A.act t p,0)) := by
    simpa only [id_eq,sub_self] using
      (tendsto_const_nhds (x := A.act t p)).prodMk_nhds
        ((tendsto_id : Tendsto id (𝓝 t) (𝓝 t)).sub_const t)
  filter_upwards [hc ((F.openU j).mem_nhds hj),
    hd.eventually ((F.box j).clock_shift (F.source hj))] with s hs he
  change (F.box j).clock (A.act (s-t) (A.act t p)) = _ at he
  rw [A.add,sub_add_cancel] at he
  rw [F.reads_at hs,F.reads_at hj,he]
  congr 1
  ring

/-- Passage identity.
Use connectedness of the time axis to extend the identity at time zero. -/
theorem passage (hp : p ∈ F.U i) (ht : A.act t p ∈ F.U j) :
    F.Walk i j ((F.box j).clock (A.act t p) - (F.box i).clock p - t) := by
  apply (F.reads_at ht).mp
  rw [(F.reads_locally i p).apply_eq_of_preconnectedSpace t 0]
  have hh : A.act 0 p ∈ F.U i := by rw [A.zero]; exact hp
  rw [F.reads_at hh,A.zero,sub_self,sub_zero]
  exact Walk.refl i


/-- Reference chains.
Transitivity supplies a chain to each chosen patch. -/
theorem references (ht : A.Transitive) (i : ι) :
    ∃ r : ι → ℝ, ∀ j, F.Walk i j (r j) := by
  have h (j : ι) : ∃ t, F.Walk i j t := by
    obtain ⟨t,_,p,hp,h⟩ := ht _ _ (F.openU i) (F.connected i).1 (F.openU j) (F.connected j).1
    exact ⟨_,F.passage hp h⟩
  choose r hr using h
  exact ⟨r,hr⟩

/-- Closed transition values.
Close each transition by the two reference chains. -/
def values (r : ι → ℝ) : Set ℝ :=
  ⋃ j, ⋃ k, (fun t => r j + t - r k) '' (F.jump j k '' (F.U j ∩ F.U k))

/-- Finiteness of the values.
Take the union over the finite atlas. -/
theorem finite_values [Finite ι] (r : ι → ℝ) : (F.values r).Finite :=
  finite_iUnion fun j => finite_iUnion fun k => (F.finite_jumps j k).image _

/-- Reduction of a chain.
Express the adjusted displacement using the closed transition values. -/
theorem Walk.reduce {F : ClockAtlas A ι} (r : ι → ℝ) (h : F.Walk j k t) :
    r j + t - r k ∈ AddSubgroup.closure (F.values r) := by
  induction h with
  | refl j => simp
  | edge h₁ h₂ =>
    exact AddSubgroup.subset_closure (mem_iUnion.mpr ⟨_,mem_iUnion.mpr
      ⟨_,⟨_,⟨_,⟨h₁,h₂⟩,rfl⟩,rfl⟩⟩⟩)
  | join _ _ h₁ h₂ =>
    convert (AddSubgroup.closure (F.values r)).add_mem h₁ h₂ using 1
    ring
  | reverse _ h =>
    convert (AddSubgroup.closure (F.values r)).neg_mem h using 1
    ring

/-- Generation of the period group.
The finite transition values generate all closed displacements. -/
theorem generated {r : ι → ℝ} (hr : ∀ j, F.Walk i j (r j)) :
    AddSubgroup.closure (F.values r) = F.periods i := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    intro t ht
    obtain ⟨j,k,u,⟨p,⟨hj,hk⟩,rfl⟩,rfl⟩ := mem_iUnion₂.mp ht
    change F.Walk i i (r j+F.jump j k p-r k)
    rw [sub_eq_add_neg]
    exact ((hr j).join (.edge hj hk)).join (hr k).reverse
  intro t ht
  change F.Walk i i t at ht
  simpa only [add_sub_cancel_left] using ht.reduce r

end Flows.Anosov.Flow.Plante.ClockAtlas

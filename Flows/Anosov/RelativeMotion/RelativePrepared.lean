module

public import Flows.Anosov.RelativeMotion.RelativeExtend

/-! # Passages with fixed initial disks -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Box A} {p : M} {δ r : ℝ} {T : Chain A}

/-- Prepared chain.
Require tracking of sufficiently small rectangles. -/
def Chain.Prepared (T : Chain A) (P : Parameters A) (U : Box A)
    (p : M) {r : ℝ} (hr : r ≤ P.r) :=
  ∀ n (R : Slice U n r), R.point R.x₀ R.y₀ = p →
    (widen R hr).Tracks P.s (T.cut n) ∧
    ∀ x ∈ R.I, ∀ y ∈ R.J, (T.cut n).follows (R.point x y)

/-- Uniform tracking radius.
Pass from the centered chain to a prepared one. -/
theorem Parameters.prepared (P : Parameters A) (hd : 0 < δ) :
    ∃ r > 0, ∃ hr : r ≤ P.r, ∀ U ∈ P.s, ∀ p : M, (U.b p).2 = 0 →
      ∀ T : Chain A, T.W 0 = U → T.Centered P p δ → T.Prepared P U p hr := by
  obtain ⟨a,ha,hc⟩ := close_slices P.s P.nonempty P.cover hd
  refine ⟨min a P.r,lt_min ha P.radius,min_le_right _ _,?_⟩
  intro U hu p hz T he ht n R hp
  subst p
  have h : Close R δ := hc U hu n (widen R (min_le_left _ _)) hz
  have hf : ∀ x ∈ R.I, ∀ y ∈ R.J, (T.cut n).follows (R.point x y) :=
    fun x hx y hy => ht.follows (fun i hi => (h x hx y hy i hi).1)
  refine ⟨⟨he,fun i _ => ht.boxes i,0,by simp,?_⟩,hf⟩
  intro x hx y hy
  rw [A.zero]
  exact ⟨hf x hx y hy,R.labels x hx y hy,
    ht.follows (fun i hi => (h x hx y hy i hi).2.1),(h x hx y hy 0 (Nat.zero_le _)).2.2⟩

/-- Retention under a change of label.
Move the initial point along the unstable side with the stable label fixed. -/
theorem Parameters.retain (P : Parameters A) :
    ∃ r > 0, ∃ hr : r ≤ P.r, ∀ U ∈ P.s,
      ∀ x ∈ ball (0:ℝ) U.r, ∀ y ∈ ball (0:ℝ) U.r,
      ∃ T : Chain A, T.Prepared P U (disk U.b (x,y)) hr ∧
      ∀ m : ℕ, ∀ᶠ u in 𝓝 x,
        ∃ S : Chain A, T.Agree S m ∧ S.Prepared P U (disk U.b (u,y)) hr := by
  obtain ⟨δ,hδ,he⟩ := P.extend
  obtain ⟨r,hr,hr',hp⟩ := P.prepared hδ
  refine ⟨r,hr,hr',?_⟩
  intro U hu x hx y hy
  obtain ⟨hc,hz⟩ := core_disk (U := U) hx hy
  obtain ⟨T,hT,ht,h⟩ := he U hu _ hc
  refine ⟨T,hp U hu _ hz T hT ht,?_⟩
  intro m
  have hd : ContinuousAt (fun u : ℝ => disk U.b (u,y)) x := by
    have ha : ((x,y),(0:ℝ)) ∈ U.b.target :=
      U.toWindow.disk_target ⟨subset_closure hx,subset_closure hy⟩
    exact (U.b.symm.continuousAt ha).comp (f := fun u : ℝ => ((u,y),(0:ℝ)))
      ((continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const)
  filter_upwards [hd.eventually (h m),isOpen_ball.mem_nhds hx] with u hs hu'
  obtain ⟨S,ha,hs⟩ := hs
  have hw : S.W 0 = U := (ha.boxes 0 (Nat.zero_le _)).symm.trans hT
  exact ⟨S,ha,hp U hu _ (core_disk (U := U) hu' hy).2 S hw hs⟩

end Flows.Anosov.Relative

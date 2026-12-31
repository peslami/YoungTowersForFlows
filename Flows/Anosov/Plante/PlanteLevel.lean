module

public import Flows.Anosov.Plante.PlanteElapsed
public import Mathlib.Analysis.Normed.Group.Uniform

/-! # Compact levels of the integral atlas -/

@[expose] public section
open Set Filter Metric Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {d : ℝ} {i j k : ι} {x : M}
    (G : F.Integral)
variable {b t : ℝ}

/-- Level modulo integers.
Use the value of a local clock modulo integer translations. -/
def level (b : ℝ) := {x | ∃ i, x ∈ F.U i ∧ ∃ n : ℤ, G.f i x - b = n}

/-- Chart independence.
Transfer the level identity by the integer transition. -/
theorem level_iff (hi : x ∈ F.U i) :
    x ∈ G.level b ↔ ∃ n : ℤ, G.f i x - b = n := by
  refine ⟨?_,fun h => ⟨i,hi,h⟩⟩
  rintro ⟨j,hj,n,hn⟩
  obtain ⟨m,hm⟩ := G.transition j i x hj hi
  exact ⟨m+n,by rw [Int.cast_add,← hm.self_of_nhds,← hn]; ring⟩

/-- Closedness of levels.
Use discreteness of the integer lattice in local coordinates. -/
theorem closed (b : ℝ) : IsClosed (G.level b) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨i,hi⟩ := F.covers y
  have hx : G.f i y - b ∈ (Set.range ((↑) : ℤ → ℝ))ᶜ :=
    fun ⟨n,hn⟩ => hy ((G.level_iff hi).mpr ⟨n,hn.symm⟩)
  have hc := (G.smooth i y hi).continuousAt.sub_const b
  filter_upwards [(F.openU i).mem_nhds hi,hc (Real.isOpen_compl_range_intCast.mem_nhds hx)]
    with z hz ht
  intro h
  obtain ⟨n,hn⟩ := (G.level_iff hz).mp h
  exact ht ⟨n,hn.symm⟩

/-- Compactness of levels.
Apply closedness in the compact ambient manifold. -/
theorem level_compact (b : ℝ) : IsCompact (G.level b) := by
  let := A.compact
  exact (G.closed b).isCompact

/-- Transport of levels.
Propagate the local variation formula by connectedness of the time axis. -/
theorem follows (p : M) (t b : ℝ) :
    A.act t p ∈ G.level (b+G.elapsed p t) ↔ p ∈ G.level b := by
  let H := fun t => A.act t p ∈ G.level (b+G.elapsed p t)
  have h : IsLocallyConstant H := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    obtain ⟨i,hi⟩ := F.covers (A.act u p)
    have hc : ContinuousAt (fun t => A.act t p) u :=
      (A.trajectories p u).mdifferentiableAt.continuousAt
    filter_upwards [hc ((F.openU i).mem_nhds hi),G.local_change p hi] with v hv he
    unfold H
    rw [G.level_iff hv,G.level_iff hi]
    rw [show G.f i (A.act v p) - (b+G.elapsed p v) =
      G.f i (A.act u p) - (b+G.elapsed p u) by linarith]
  change H t ↔ _
  rw [h.apply_eq_of_preconnectedSpace t 0]
  unfold H
  rw [G.elapsed_zero,add_zero,A.zero]

/-- Criterion for return.
A return occurs exactly at an integer increment. -/
theorem return_iff (hx : x ∈ G.level 0) (t : ℝ) :
    A.act t x ∈ G.level 0 ↔ ∃ n : ℤ, G.elapsed x t = n := by
  obtain ⟨i,hi⟩ := F.covers (A.act t x)
  obtain ⟨m,hm⟩ := (G.level_iff hi).mp ((G.follows x t 0).mpr hx)
  rw [G.level_iff hi]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n-m,by rw [Int.cast_sub,← hn,← hm]; ring⟩
  rintro ⟨n,hn⟩
  exact ⟨m+n,by rw [Int.cast_add,← hm,← hn]; ring⟩

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral

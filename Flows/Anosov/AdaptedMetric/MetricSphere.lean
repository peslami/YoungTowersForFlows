module

public import Flows.Anosov.AdaptedMetric.MetricComparison

/-! # Compactness of the unit tangent bundle -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Smoothing
open Flows.Anosov.Equilibrium
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
local notation "TM" => (fun x : M => TangentSpace I₃ x)
local notation "T" => TangentBundle I₃ M

open Metric

/-- All comparisons of energies use unit vectors
for the original smooth metric. -/
def unitVectors : Set T := {z | A.len z.1 z.2 = 1}

/-- A compact set in a single tangent trivialization
contains the unit vectors over a neighborhood of its center. -/
theorem near_units (x : M) :
    letI := A.smooth
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ K : Set T,
      IsCompact K ∧ ∀ z ∈ unitVectors A, z.1 ∈ U → z ∈ K := by
  let := A.smooth
  let := A.compact
  let := A.metric
  let e := trivializationAt Space TM x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hg : IsContinuousRiemannianBundle Space TM := by
    obtain ⟨g,hg,he⟩ := A.regular.exists_contMDiff
    exact ⟨g,hg.continuous,he⟩
  obtain ⟨C,_,hc⟩ := lengthIn_local A.metric hg x
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (e.open_baseSet.mem_nhds hx) hc)
  let s := closedBall x r ×ˢ closedBall (0 : Space) C
  let F := fun z : M × Space => (⟨z.1,e.symm z.1 z.2⟩ : T)
  refine ⟨ball x r,isOpen_ball,mem_ball_self hr,F '' s,
    ((isCompact_closedBall x r).prod (isCompact_closedBall (0 : Space) C)).image_of_continuousOn
      (e.continuousOn_symm.mono (fun z hz => ⟨(h hz.1).1,mem_univ _⟩)),?_⟩
  rintro ⟨y,v⟩ hv hy
  obtain ⟨he,hb⟩ := h (ball_subset_closedBall hy)
  refine ⟨(y,e.continuousLinearMapAt ℝ y v),⟨ball_subset_closedBall hy,?_⟩,?_⟩
  · change A.len y v = 1 at hv
    rw [mem_closedBall,dist_zero_right]
    exact (hb v).1.trans_eq (by change C * A.len y v = C; rw [hv,mul_one])
  · dsimp only [F]
    rw [← Trivialization.symmL_apply (R := ℝ) _ he,e.symmL_continuousLinearMapAt he]

/-- Uniform estimates may be made on the entire
compact set of original unit vectors. -/
theorem compact_units :
    letI := A.smooth
    IsCompact (unitVectors A) := by
  let := A.smooth
  let := A.compact
  choose U ho hx K hk h using near_units A
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  have hc : Continuous (fun z : T => A.len z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun _ => A.len_continuous continuousAt_id
  refine (s.isCompact_biUnion fun x _ => hk x).of_isClosed_subset
    (isClosed_eq hc continuous_const) ?_
  intro z hz
  obtain ⟨x,hx,hz'⟩ := mem_iUnion₂.mp (hs (mem_univ z.1))
  exact mem_iUnion₂.mpr ⟨x,hx,h x z hz hz'⟩

end Flows.Anosov.Smoothing
end

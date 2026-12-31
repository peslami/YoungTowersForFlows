module

public import Flows.Anosov.Geometry.Distortion

/-! # A finite atlas of aligned frames -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Normal
local notation "I₃" => 𝓘(ℝ, Space)
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {L K : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}

/-- Aligned atlas.
Use relatively compact patches where alignment persists at every point of the closure. -/
structure Atlas (A : Flow M) (L K : ∀ x : M, Submodule ℝ (TangentSpace I₃ x))
    (ι : Type) where
  b : ι → Chart M
  U : ι → Set Coordinates
  smooth : ∀ i, Smooth (b i)
  openU : ∀ i, IsOpen (U i)
  compact : ∀ i, IsCompact (closure (U i))
  target : ∀ i, closure (U i) ⊆ (b i).target
  aligned : ∀ i, ∀ y ∈ closure (U i), ∀ᶠ p in 𝓝 ((b i).symm y), Aligned A (b i) L K p
  covers : ∀ p, ∃ i, p ∈ (b i).source ∧ b i p ∈ U i

/-- Shrinking a patch.
Choose a closed ball inside the region of alignment in coordinates. -/
theorem shrink {p : M} {b : Chart M} (h : ∀ᶠ x in 𝓝 p, Aligned A b L K x) :
    ∃ U : Set Coordinates, b p ∈ U ∧ IsOpen U ∧ IsCompact (closure U) ∧
      closure U ⊆ b.target ∧ ∀ y ∈ closure U, ∀ᶠ x in 𝓝 (b.symm y), Aligned A b L K x := by
  have hp := h.self_of_nhds.1
  have ht := b.open_target.mem_nhds (b.map_source hp)
  have hv : ∀ᶠ y in 𝓝 (b p), ∀ᶠ x in 𝓝 (b.symm y), Aligned A b L K x := by
    refine (b.symm.continuousAt (b.map_source hp)).eventually
      (p := fun q => ∀ᶠ x in 𝓝 q, Aligned A b L K x) ?_
    rw [b.left_inv hp]
    exact h.eventually_nhds
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem ht hv)
  have hs' : closure (Metric.ball (b p) r) ⊆ Metric.closedBall (b p) r :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  exact ⟨_,Metric.mem_ball_self hr,Metric.isOpen_ball,
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hs',
    fun _ hy => (hs (hs' hy)).1,fun _ hy => (hs (hs' hy)).2⟩

/-- Finite aligned atlas.
Extract a finite subcover by the inverse images of open patches. -/
theorem atlas (A : Flow M)
    (h : ∀ p, ∃ b : Chart M, Smooth b ∧ ∀ᶠ x in 𝓝 p, Aligned A b L K x) :
    ∃ ι : Type, Finite ι ∧ Nonempty (Atlas A L K ι) := by
  let := A.compact
  choose b hb ha using h
  choose U hm ho hc ht hn using fun p => shrink (ha p)
  let V := fun p => (b p).source ∩ b p ⁻¹' U p
  have hv (p) : IsOpen (V p) := (b p).isOpen_inter_preimage (ho p)
  have hs : (univ : Set M) ⊆ ⋃ p, V p := fun p _ =>
    mem_iUnion.mpr ⟨p,(ha p).self_of_nhds.1,hm p⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V hv hs
  refine ⟨↥s,inferInstance,⟨fun i => b i,fun i => U i,fun i => hb i,fun i => ho i,
    fun i => hc i,fun i => ht i,fun i => hn i,?_⟩⟩
  intro p
  obtain ⟨q,hq,hp⟩ := mem_iUnion₂.mp (hs (mem_univ p))
  exact ⟨⟨q,hq⟩,hp⟩

/-- Common norm comparison.
Take a common upper bound over the finite atlas. -/
theorem Atlas.comparison [Finite ι] (H : Atlas A L K ι) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, Comparison A (H.b i) (closure (H.U i)) C := by
  choose c _ h using fun i => (H.smooth i).comparison A (H.compact i) (H.target i)
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 C,le_max_left _ _,fun i y hy v => ?_⟩
  have hl : c i ≤ max 1 C := (hC (Set.mem_range_self i)).trans (le_max_right _ _)
  obtain ⟨h₁,h₂⟩ := h i y hy v
  let := A.metric
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)),
    h₂.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))⟩

end Flows.Anosov.Flow.Normal

module

public import Flows.Anosov.AdaptedMetric.MetricWeighted
public import Flows.Anosov.AdaptedMetric.MetricDecay

/-! # Combining local approximations by a smooth partition of unity -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Smoothing
open Flow.Plante.ClockAtlas
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
variable [IsManifold I₃ ∞ M]
local instance : CompactSpace (unitVectors A) :=
  isCompact_iff_compactSpace.mp (compact_units A)

/-- In a finite smooth partition the derivatives of the weights
sum to zero. Both coordinates of the weighted pullbacks sum exactly. -/
theorem weighted_sum {ι : Type} [Fintype ι] (t : ℝ)
    (f : ι → M → ℝ) (hf : ∀ i, ContMDiff I₃ I₁ ∞ (f i))
    (ho : ∀ x, ∑ i, f i x = 1) :
    ∑ i, weighted A t (f i) (hf i) = (values A).curry t := by
  have hd (x : M) : ∑ i, rate A (f i) x = 0 := by
    have h : HasDerivAt (fun u => ∑ i, f i (A.act u x)) (∑ i, rate A (f i) x) 0 :=
      HasDerivAt.fun_sum fun i _ => rate_deriv A ((hf i).of_le (by simp)) x
    simp only [ho] at h
    exact h.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  ext z
  · rw [ContinuousMap.sum_apply,Prod.fst_sum]
    change ∑ i, f i z.val.1 * A.tangentEnergy z.val.1 z.val.2 t = A.tangentEnergy z.val.1 z.val.2 t
    rw [← Finset.sum_mul,ho,one_mul]
  rw [ContinuousMap.sum_apply,Prod.snd_sum]
  change ∑ i, (rate A (f i) z.val.1 * A.tangentEnergy z.val.1 z.val.2 t +
    f i z.val.1 * initial A (lift A z.val t)) = initial A (lift A z.val t)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,hd,zero_mul,zero_add,ho,one_mul]

/-- A finite subcover and a subordinate smooth
partition yield the pullback approximation on all unit vectors. -/
theorem global_pullbacks
    (h : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ (t : ℝ) (η : M → ℝ) (hη : ContMDiff I₃ I₁ ∞ η),
        tsupport η ⊆ U → weighted A t η hη ∈ (realizable A).topologicalClosure)
    (t : ℝ) : (values A).curry t ∈ (realizable A).topologicalClosure := by
  let := A.compact
  choose U ho hx hs using h
  obtain ⟨s,hc⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  let V := fun i : ↥s => U i.val
  have hv : univ ⊆ ⋃ i, V i := by
    intro x h'
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hc h')
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩
  obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I₃ isClosed_univ V
    (fun i => ho i.val) hv
  let g := fun i => (f i : M → ℝ)
  have hg (i) : ContMDiff I₃ I₁ ∞ (g i) := (f i).contMDiff
  have he (x : M) : ∑ i, g i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype,g] using f.sum_eq_one (mem_univ x)
  rw [← weighted_sum A t g hg he]
  exact Submodule.sum_mem _ fun i _ => hs i.val t (g i) (hg i) (hf i)

/-- The local approximations give one smooth metric
with both all-time inequalities of CPZ Definition 5.3. -/
theorem contraction_of_local
    (h : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ (t : ℝ) (η : M → ℝ) (hη : ContMDiff I₃ I₁ ∞ η),
        tsupport η ⊆ U → weighted A t η hη ∈ (realizable A).topologicalClosure) :
    Smoothing.FlowMetric A :=
  contraction_of_pullbacks A (global_pullbacks A h)

end Flows.Anosov.Smoothing

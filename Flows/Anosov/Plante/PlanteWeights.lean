module

public import Flows.Anosov.Plante.PlanteInteger
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Weights for adjusting the local clocks -/

@[expose] public section
open Set Filter Metric Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    (F : ClockAtlas A ι) {d : ℝ} {i j k : ι} {x : M}

/-- Orbital derivative.
Evaluate the differential in the direction of the generator. -/
def rate (A : Flow M) (f : M → ℝ) (x : M) :=
  (show ℝ from mfderiv I₃ I₁ f x (A.X x))

variable {f : M → ℝ}
/-- Continuity along the manifold.
Pair a continuous differential with the continuous generator. -/
theorem rate_continuous (A : Flow M) (hf : ContMDiff I₃ I₁ 1 f) :
    Continuous (rate A f) := by
  let := A.smooth
  have h : Continuous (fun z : TangentBundle I₁ ℝ => (z.2 : ℝ)) :=
    (tangentBundleModelSpaceHomeomorph (I := I₁)).continuous.snd
  exact h.comp ((hf.continuous_tangentMap (by decide)).comp A.generator.continuous)

/-- Time derivative.
Compose the function with the orbit through the prescribed point. -/
theorem rate_deriv (A : Flow M) (hf : ContMDiff I₃ I₁ 1 f) (x : M) :
    HasDerivAt (fun t => f (A.act t x)) (rate A f x) 0 := by
  have h := A.trajectories x 0
  have h₁ := hf.mdifferentiable one_ne_zero (A.act 0 x)
  have hd := h₁.comp 0 h.mdifferentiableAt
  have he := mfderiv_comp_apply 0 h₁ h.mdifferentiableAt 1
  rw [mfderiv_eq_fderiv,h.mfderiv] at he
  have hh : fderiv ℝ (f ∘ fun t => A.act t x) 0 1 = rate A f x := by
    refine he.trans ?_
    change mfderiv I₃ I₁ f _ ((1:ℝ) • A.X _) = _
    rw [one_smul,A.zero]
    rfl
  rw [← hh]
  exact (mdifferentiableAt_iff_differentiableAt.mp hd).hasFDerivAt.hasDerivAt

variable [Fintype ι]

/-- Weights subordinate to the atlas.
Include a common bound on the sum of absolute orbital derivatives. -/
structure Weights where
  fn : ι → M → ℝ
  bound : ℝ
  nonneg : 0 ≤ bound
  smooth : ∀ i, ContMDiff I₃ I₁ 1 (fn i)
  support : ∀ i, tsupport (fn i) ⊆ F.U i
  one : ∀ x, ∑ i, fn i x = 1
  rates : ∀ x, (∑ i, |rate A (fn i) x|) ≤ bound

/-- Choice of weights.
Use a smooth partition of unity and compactness. -/
theorem weights : Nonempty F.Weights := by
  let := A.smooth
  let := A.compact
  let := A.connected
  obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I₃
    (isClosed_univ : IsClosed (univ : Set M)) F.U F.openU
    (fun p _ => mem_iUnion.mpr (F.covers p))
  let g := fun i => (f i : M → ℝ)
  have hg (i : ι) : ContMDiff I₃ I₁ 1 (g i) := (f i).contMDiff.of_le (by simp)
  have hc : Continuous (fun x => ∑ i, |rate A (g i) x|) :=
    continuous_finsetSum _ (fun i _ => (rate_continuous A (hg i)).abs)
  obtain ⟨x,_,h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  refine ⟨g,∑ i, |rate A (g i) x|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),hg,hf,
    fun y => ?_,fun y => h (mem_univ y)⟩
  simpa only [finsum_eq_sum_of_fintype,g] using f.sum_eq_one (mem_univ y)

end Flows.Anosov.Flow.Plante.ClockAtlas

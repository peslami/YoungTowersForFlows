module

public import Flows.Anosov.RelativeMotion.RelativeNearby

/-! # Stable arcs over a fixed unstable label -/

@[expose] public section
open Set Real Filter Manifold Bundle
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {U : Box A} {I J : Set ℝ} {x y r : ℝ}

/-- Stable arc.
Join all pairs along strong stable arcs of bounded length. -/
def StableArc (U : Box A) (J : Set ℝ) (r x y : ℝ) :=
  let p := disk U.b (x,y)
  ((x,y),0) ∈ U.b.target ∧ p ∈ U.core ∧ ∃ q : ℝ → M, q y = p ∧ (∀ z ∈ J, (U.b (q z)).1 = (x,z)) ∧
    ∀ z ∈ J, ∀ v ∈ J, ∃ γ, Tangent A.stable γ ∧
      γ 0 = q z ∧ γ 1 = q v ∧ length A γ ≤ ENNReal.ofReal r

/-- Slice from a stable arc.
Take a single unstable label and keep all stable labels. -/
theorem StableArc.slice (h : StableArc U J r x y) (hy : y ∈ J) (n : ℕ) :
    ∃ R : Slice U n r, R.point R.x₀ R.y₀ = disk U.b (x,y) ∧ x ∈ R.I ∧ J = R.J := by
  obtain ⟨_,hp,q,hq,hl,hs⟩ := h
  have hu (u : ℝ) (_ : u ∈ ({x} : Set ℝ)) (v : ℝ) (_ : v ∈ ({x} : Set ℝ)) :
      ∃ γ, Tangent A.unstable γ ∧ γ 0 = A.act n (q y) ∧ γ 1 = A.act n (q y) ∧
        length A γ ≤ ENNReal.ofReal r := by
    let := A.metric
    refine ⟨fun _ => A.act n (q y),⟨contMDiffOn_const,?_⟩,rfl,rfl,?_⟩
    · intro t _
      simp [mfderiv_const]
    simp [length,pathELength_eq_lintegral_mfderiv_Ioo,mfderiv_const]
  exact ⟨⟨{x},J,fun _ => q,x,y,rfl,hy,hq.symm ▸ hp,
    fun u hu z hz => by rw [mem_singleton_iff.mp hu]; exact hl z hz,
    hu,fun _ _ => hs⟩,hq,rfl,rfl⟩

end Flows.Anosov.Relative

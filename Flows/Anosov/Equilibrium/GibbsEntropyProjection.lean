module

public import Flows.Anosov.Equilibrium.GibbsEntropyTracking

/-! # Uniform control in a neighborhood of the center of the chart -/

@[expose] public section
open Set Metric MeasureTheory Real Flows.Framework Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flows.Anosov.Flow LeafDistance Relative Transverse Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ}
variable {U : Passage.Box A} {z : M} {a : ℝ} {D : LeafDistance A ℝ a}
    {f : ℝ → ℝ}

/-- Heights at the center.
The two shifts and the separation from the projected point vanish at
the center of the adapted coordinates. -/
theorem center_limits (hz : z ∈ U.b.source) (he : U.b z = 0)
    (hf : ContinuousOn f (labels U))
    (hp : ∀ u ∈ labels U, D.point (f u) = (outer_origin U).oU u 0) :
    let H := outer_origin U
    let g := fun x => f (U.b x).1.1
    Tendsto H.unstableHeight (𝓝 z) (𝓝 0) ∧ Tendsto H.stableHeight (𝓝 z) (𝓝 0) ∧
      Tendsto g (𝓝 z) (𝓝 (g z)) ∧
      Tendsto (fun x => dist (D.point (g x)) x) (𝓝 z) (𝓝 0) := by
  intro H g
  have hi : labels U ∈ 𝓝 (0:ℝ) := closedBall_mem_nhds _ (by linarith [U.pos])
  have hj : H.I ×ˢ H.J ∈ 𝓝 (U.b z).1 := by rw [he]; exact prod_mem_nhds hi hi
  have hc := U.b.continuousAt hz
  have hi' : labels U ∈ 𝓝 (U.b z).1.1 := by rw [he]; exact hi
  have hg : ContinuousAt g z := (hf.continuousAt hi').comp (f := fun x => (U.b x).1.1) hc.fst.fst
  obtain ⟨hs,hu,_⟩ := H.borel_origins ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have h₁ : ContinuousAt H.unstableHeight z :=
    hc.snd.sub ((hu.continuousAt hj).comp (f := fun x => (U.b x).1) hc.fst)
  have h₂ : ContinuousAt H.stableHeight z :=
    hc.snd.sub ((hs.continuousAt hj).comp (f := fun x => (U.b x).1) hc.fst)
  have hu' : H.u 0 0 = 0 := by
    simp [Heights.u,H,outer_origin,disk_origin,Circulation.Form.unstableOrigin]
  have hs' : H.s 0 0 = 0 := by
    simp [Heights.s,H,outer_origin,disk_origin,Circulation.Form.stableOrigin]
  have h₃ : D.point (g z) = z := by
    unfold g
    rw [he]
    change D.point (f 0) = _
    rw [hp 0 (mem_of_mem_nhds hi)]
    change H.oU 0 0 = _
    rw [Heights.oU,hu',A.zero]
    change U.b.symm 0 = _
    rw [← he,U.b.left_inv hz]
  have h₄ := (D.continuous.continuousAt.comp hg).dist (continuousAt_id (x := z))
  refine ⟨?_,?_,hg,?_⟩
  · simpa [Heights.unstableHeight,he,hu'] using h₁.tendsto
  · simpa [Heights.stableHeight,he,hs'] using h₂.tendsto
  simpa [Function.comp_def,h₃] using h₄

/-- A neighborhood for projection.
Project each point onto the same strong unstable center arc.
The cost comparison and orbit separation estimates hold at all
nonnegative elapsed times. -/
theorem projection_near (hz : z ∈ U.b.source) (he : U.b z = 0)
    (hf : ContinuousOn f (labels U))
    (hp : ∀ u ∈ labels U, D.point (f u) = (outer_origin U).oU u 0)
    (hφ : HolderControl φ α K) (ha : 0 < α) (P : ℝ) {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ) :
    let g := fun x => f (U.b x).1.1
    ∃ W : Set M, IsOpen W ∧ z ∈ W ∧ W ⊆ U.core ∧
    (∀ x ∈ W, ∀ y ∈ W, dist (g x) (g y) < δ) ∧
    ∃ B : ℝ, ∀ x ∈ W, ∀ t : ℝ, 0 ≤ t →
      dist (A.act t (D.point (g x))) (A.act t x) < r ∧
      A.logCost φ P t (D.point (g x)) ≤ A.logCost φ P t x + B := by
  intro g
  let H := outer_origin U
  obtain ⟨hu,hs,hg,hn⟩ := center_limits hz he hf hp
  obtain ⟨b,R,hb,hR,h⟩ := projection_tracks U
  obtain ⟨ε,B,hε,h'⟩ := projection_bounds A hφ ha hb hR hr P
  have h₀ : z ∈ U.core := ⟨hz,he.symm ▸ mem_ball_self U.pos⟩
  have h₁ : ∀ᶠ x in 𝓝 z, |H.unstableHeight x| < 1 :=
    hu.abs.eventually_lt_const (by norm_num)
  have h₂ : ∀ᶠ x in 𝓝 z, |H.stableHeight x| < ε :=
    hs.abs.eventually_lt_const (by simpa using hε)
  have h₃ : ∀ᶠ x in 𝓝 z, dist (g x) (g z) < δ/2 :=
    hg (ball_mem_nhds _ (half_pos hd))
  obtain ⟨W,hw,ho,hw'⟩ := _root_.mem_nhds_iff.mp
    ((U.open_core.eventually_mem h₀).and (h₁.and (h₂.and (h₃.and (hn.eventually_lt_const hε)))))
  refine ⟨W,ho,hw',fun _ hx => (hw hx).1,?_,B,?_⟩
  · intro x hx y hy
    have h₄ (u) (hu : u ∈ W) : dist (g u) (g z) < δ/2 := (hw hu).2.2.2.1
    linarith only [h₄ x hx,h₄ y hy,dist_triangle_right (g x) (g y) (g z)]
  intro x hx
  obtain ⟨hx',h₁',h₂',_,h₃'⟩ := hw hx
  have hn' : U.b x ∈ closedBall 0 (2*U.r) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [U.pos]))) hx'.2
  have hy : A.Tracks (D.point (g x)) x (H.stableHeight x) b R := by
    unfold g
    rw [hp _ (outer_labels U hn').1]
    exact h x hx' h₁'.le
  exact h' _ _ _ hy h₃' h₂'

end Flows.Anosov.Equilibrium

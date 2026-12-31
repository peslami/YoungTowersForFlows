module

public import Flows.Anosov.RelativeMotion.RelativeDisks
public import Flows.Anosov.Visits.RelativeLiftSpeed

/-! # Stable lifts on short intervals -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {r δ : ℝ} {b : Chart M} {p : ℝ × ℝ}

/-- Two successive lifts.
Control the second lift by a speed bound. -/
def Lifts (A : Flow M) (b : Chart M) (r : ℝ) (p u v : ℝ × ℝ) :=
  let t := A.advance b p u 0
  A.Inside b p u 0 ∧ A.Inside b u v t ∧ Speed A b u v t r

/-- Lifts near a disk point.
Use the small speed estimate near the common endpoint. -/
theorem lifts_near (hr : 0 < r) (hb : A.Adapted b) (hp : (p,(0:ℝ)) ∈ b.target) :
    ∀ᶠ w in 𝓝 (p,p,p), Lifts A b r w.1 w.2.1 w.2.2 := by
  have h₁ := continuousAt_fst (p := (p,p,p))
  have h₂ := (continuousAt_snd (p := (p,p,p))).fst
  have h₃ := (continuousAt_snd (p := (p,p,p))).snd
  have h₀ : Tendsto (fun _ => (0:ℝ)) (𝓝 (p,p,p)) (𝓝 0) := tendsto_const_nhds
  exact (hb.inside hp h₁ h₂ h₀).and
    (small_speed hr hb hp h₂ h₃ (hb.advance_limit hp h₁ h₂ h₀))

/-- Uniform radius on the disk.
Apply compactness to the local existence of lifts. -/
theorem lifts (U : Box A) (hr : 0 < r) :
    ∃ δ > 0, ∀ p ∈ closedBall (0:ℝ × ℝ) U.r, ∀ u ∈ ball p δ, ∀ v ∈ ball p δ,
      Lifts A U.b r p u v := by
  let d := fun p : ℝ × ℝ => (p,p,p)
  let V := {w : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | Lifts A U.b r w.1 w.2.1 w.2.2}
  have hk := (isCompact_closedBall (0:ℝ × ℝ) U.r).image
    (show Continuous d from continuous_id.prodMk (continuous_id.prodMk continuous_id))
  have hs : d '' closedBall 0 U.r ⊆ interior V := by
    rintro _ ⟨p,hp,rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply lifts_near hr U.adapted
    apply U.outer
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le ((mem_closedBall.mp hp).trans (by linarith [U.pos]))
      (by change dist (0:ℝ) 0 ≤ _; rw [dist_self]; linarith [U.pos])
  obtain ⟨δ,hδ,hd⟩ := hk.exists_thickening_subset_open isOpen_interior hs
  refine ⟨δ,hδ,?_⟩
  intro p hp u hu v hv
  have h : (p,u,v) ∈ thickening δ (d '' closedBall 0 U.r) := by
    refine mem_thickening_iff.mpr ⟨d p,mem_image_of_mem d hp,?_⟩
    rw [Prod.dist_eq,Prod.dist_eq]
    exact max_lt (by simpa [d] using hδ) (max_lt hu hv)
  exact interior_subset (hd h)

/-- Short stable arcs.
Join pairs of nearby stable labels on the lifted interval. -/
theorem short_arcs (U : Box A) (hr : 0 < r) :
    ∃ δ > 0, ∀ x ∈ ball (0:ℝ) U.r, ∀ J ⊆ ball (0:ℝ) U.r, ∀ a ∈ J,
      J ⊆ ball a δ → StableArc U J r x a := by
  obtain ⟨δ,hδ,h⟩ := lifts U hr
  refine ⟨δ,hδ,?_⟩
  intro x hx J hJ a ha hj
  have hp : (x,a) ∈ ball (0:ℝ × ℝ) U.r := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt hx (hJ ha)
  have ht : ((x,a),(0:ℝ)) ∈ U.b.target :=
    U.toWindow.disk_target ⟨subset_closure hx,subset_closure (hJ ha)⟩
  have hz (y) (hy : y ∈ J) : (x,y) ∈ ball (x,a) δ := by
    rw [mem_ball,Prod.dist_eq,dist_self]
    exact max_lt hδ (hj hy)
  have hh (y) (hy : y ∈ J) (v) (hv : v ∈ J) := h _ (ball_subset_closedBall hp)
    _ (hz y hy) _ (hz v hv)
  let t := fun y => A.advance U.b (x,a) (x,y) 0
  refine ⟨ht,⟨U.b.map_target ht,?_⟩,fun y => U.b.symm ((x,y),t y),?_,?_,?_⟩
  · change U.b (U.b.symm ((x,a),0)) ∈ ball 0 U.r
    rw [U.b.right_inv ht,mem_ball,Prod.dist_eq]
    exact max_lt hp (by change dist (0:ℝ) 0 < _; rw [dist_self]; exact U.pos)
  · simp [t,advance,height,integral_y,disk]
  · intro y hy
    exact congrArg Prod.fst (U.b.right_inv (hh y hy y hy).1.last)
  intro y hy v hv
  obtain ⟨_,hi,hs⟩ := hh y hy v hv
  obtain ⟨γ,hg,h₀,h₁,hl⟩ := speed_arc U.adapted hi hs rfl
  refine ⟨γ,hg,h₀,?_,hl⟩
  have e : A.advance U.b (x,y) (x,v) (t y) = t v := by
    simp only [t,advance,height,integral_y]
    have g := U.toWindow.heights.regular
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (g.vertical x hx a (hJ ha) y (hJ hy)) (g.vertical x hx y (hJ hy) v (hJ hv))]
    ring
  exact h₁.trans (by rw [show A.advance U.b (x,y) (x,v)
    (A.advance U.b (x,a) (x,y) 0) = t v from e])

end Flows.Anosov.Relative

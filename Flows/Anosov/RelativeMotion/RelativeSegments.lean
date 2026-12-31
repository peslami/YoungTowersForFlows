module

public import Flows.Anosov.RelativeMotion.RelativeArcLength

/-! # Short sequences of lifts -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {p : ℝ × ℝ} {r : ℝ}

/-- Three lifted segments.
Require a speed bound on the third segment. -/
def Segments (U : Box A) (r : ℝ) (p u v w : ℝ × ℝ) :=
  let t := A.advance U.b p u 0
  let a := A.advance U.b u v t
  (u,t) ∈ closedBall 0 (2*U.r) ∧ A.Inside U.b p u 0 ∧ A.Inside U.b u v t ∧
    A.Inside U.b v w a ∧ Speed A U.b v w a r

/-- Lifts at nearby labels.
Use convergence to a common disk point. -/
theorem segments_near (hr : 0 < r) (hp : p ∈ closedBall (0:ℝ × ℝ) U.r) :
    ∀ᶠ w in 𝓝 (p,p,p,p), Segments U r w.1 w.2.1 w.2.2.1 w.2.2.2 := by
  have hm : (p,(0:ℝ)) ∈ ball (0:Coordinates) (2*U.r) := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt ((mem_closedBall.mp hp).trans_lt (by linarith [U.pos]))
      (by change dist (0:ℝ) 0 < _; rw [dist_self]; linarith [U.pos])
  have h := U.outer (ball_subset_closedBall hm)
  have h₁ := continuousAt_fst (p := (p,p,p,p))
  have h₂ := (continuousAt_snd (p := (p,p,p,p))).fst
  have h₃ := (continuousAt_snd (p := (p,p,p,p))).snd.fst
  have h₄ := (continuousAt_snd (p := (p,p,p,p))).snd.snd
  have h₀ : Tendsto (fun _ => (0:ℝ)) (𝓝 (p,p,p,p)) (𝓝 0) := tendsto_const_nhds
  have ht := U.adapted.advance_limit h h₁ h₂ h₀
  have ha := U.adapted.advance_limit h h₂ h₃ ht
  exact ((h₂.tendsto.prodMk_nhds ht).eventually
    (isOpen_ball.mem_nhds hm) |>.mono (fun _ hc => ball_subset_closedBall hc)).and
      ((U.adapted.inside h h₁ h₂ h₀).and
        ((U.adapted.inside h h₂ h₃ ht).and (small_speed hr U.adapted h h₃ h₄ ha)))

/-- Uniform size.
Choose one neighborhood radius over the finite atlas. -/
theorem segments (s : Finset (Box A)) (hn : s.Nonempty) (hr : 0 < r) :
    ∃ δ > 0, ∀ U ∈ s, ∀ p ∈ closedBall (0:ℝ × ℝ) U.r, ∀ u ∈ ball p δ,
      ∀ v ∈ ball p δ, ∀ w ∈ ball p δ, Segments U r p u v w := by
  let d := fun p : ℝ × ℝ => (p,p,p,p)
  let V := fun U : Box A => {w : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
    Segments U r w.1 w.2.1 w.2.2.1 w.2.2.2}
  have hh (U : Box A) :
      ∃ δ > 0, thickening δ (d '' closedBall 0 U.r) ⊆ interior (V U) := by
    have hk := (isCompact_closedBall (0:ℝ × ℝ) U.r).image
      (show Continuous d from continuous_id.prodMk
        (continuous_id.prodMk (continuous_id.prodMk continuous_id)))
    apply hk.exists_thickening_subset_open isOpen_interior
    rintro _ ⟨p,hp,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (segments_near hr hp)
  choose a ha he using hh
  obtain ⟨W,_,hw⟩ := Finset.exists_min_image s a hn
  refine ⟨a W,ha W,?_⟩
  intro U hu p hp u hu' v hv w hw'
  have h : (p,u,v,w) ∈ thickening (a U) (d '' closedBall 0 U.r) := by
    refine mem_thickening_iff.mpr ⟨d p,mem_image_of_mem d hp,?_⟩
    rw [Prod.dist_eq,Prod.dist_eq,Prod.dist_eq]
    apply lt_of_lt_of_le _ (hw U hu)
    exact max_lt (by simpa [d] using ha W) (max_lt hu' (max_lt hv hw'))
  exact interior_subset (he U h)

end Flows.Anosov.Relative

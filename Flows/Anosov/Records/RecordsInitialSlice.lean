module

public import Flows.Anosov.Records.RecordsCellWidth
public import Flows.Anosov.RelativeMotion.RelativeTerminalWidth

/-! # An initial rectangle for a cell -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Flow Passage Relative Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Height of a short arc.
Keep the entire horizontal lift inside the initial core. -/
theorem short_height (s : Finset (Passage.Box A)) (hn : s.Nonempty) :
    ∃ δ > 0, ∀ U ∈ s, ∀ p ∈ closedBall (0:ℝ × ℝ) U.r, ∀ u ∈ ball p δ,
      A.advance U.b p u 0 ∈ ball 0 U.r := by
  let d := fun p : ℝ × ℝ => (p,p)
  let V := fun U : Passage.Box A => {w : (ℝ × ℝ) × (ℝ × ℝ) |
    A.advance U.b w.1 w.2 0 ∈ ball 0 U.r}
  have hh (U : Passage.Box A) :
      ∃ δ > 0, thickening δ (d '' closedBall 0 U.r) ⊆ interior (V U) := by
    have hk := (isCompact_closedBall (0:ℝ × ℝ) U.r).image
      (show Continuous d from continuous_id.prodMk continuous_id)
    apply hk.exists_thickening_subset_open isOpen_interior
    rintro _ ⟨p,hp,rfl⟩
    have hm : (p,(0:ℝ)) ∈ closedBall (0:Coordinates) (2*U.r) := by
      rw [mem_closedBall,Prod.dist_eq]
      exact max_le ((mem_closedBall.mp hp).trans (by linarith [U.pos]))
        (by change dist (0:ℝ) 0 ≤ _; rw [dist_self]; linarith [U.pos])
    have ht := U.adapted.advance_limit (U.outer hm) (continuousAt_fst (p := (p,p)))
      (continuousAt_snd (p := (p,p))) tendsto_const_nhds
    exact mem_interior_iff_mem_nhds.mpr (ht.eventually (ball_mem_nhds _ U.pos))
  choose a ha he using hh
  obtain ⟨W,_,hw⟩ := Finset.exists_min_image s a hn
  refine ⟨a W,ha W,?_⟩
  intro U hu p hp u hu'
  have h : (p,u) ∈ thickening (a U) (d '' closedBall 0 U.r) := by
    refine mem_thickening_iff.mpr ⟨d p,mem_image_of_mem d hp,?_⟩
    rw [Prod.dist_eq]
    apply lt_of_lt_of_le _ (hw U hu)
    exact max_lt (by simpa [d] using ha W) hu'
  exact show (p,u) ∈ V U from interior_subset (he U h)

/-- Initial slice.
Choose one radius over the finite atlas. -/
theorem initial_slice (P : Parameters A) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ U ∈ P.s, ∀ (I : ArcCell) (x y : ℝ) (J : Set ℝ),
      x ∈ I.closed → y ∈ J → I.closed ⊆ ball (0:ℝ) U.r → J ⊆ ball (0:ℝ) U.r →
      I.closed ⊆ ball x δ → J ⊆ ball y δ →
      ∃ R : Slice U 0 r, R.I = I.closed ∧ R.J = J ∧ R.point = lifted U x y ∧
        ∀ z ∈ I.closed, arc U x y z ∈ U.core := by
  obtain ⟨C,hC,hc⟩ := arc_scale P.s P.nonempty
  have hp := zero_lt_one.trans_le hC
  obtain ⟨e,he,hs⟩ := short_rectangles P.s P.nonempty hr
  obtain ⟨f,hf,ha⟩ := short_height P.s P.nonempty
  let δ := min e (min f (r/C/2))
  have hd : 0 < δ := lt_min he (lt_min hf (by positivity))
  have hm : δ ≤ e := min_le_left _ _
  have hn : δ ≤ f := (min_le_right _ _).trans (min_le_left _ _)
  have hk : δ ≤ r/C/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hd,?_⟩
  intro U hu I x y J hx hy hi hj hi' hj'
  have H := hs _ hu x y I.left I.right J hx hy hi hj
    (hi'.trans (ball_subset_ball hm)) (hj'.trans (ball_subset_ball hm))
  have hb (p : M) : (I.right-I.left) * A.un (↑(0:ℕ)) p ≤ r/C := by
    rw [Nat.cast_zero,un,A.factor_zero,mul_one]
    have h₁ := hi' (left_mem_Icc.mpr I.lt.le)
    have h₂ := hi' (right_mem_Icc.mpr I.lt.le)
    rw [mem_ball,Real.dist_eq,abs_lt] at h₁ h₂
    linarith
  obtain ⟨R,hI,hJ,hh,_⟩ := H.slice (n := 0) hp (hc _ hu) (fun p _ => hb p)
  refine ⟨R,hI,hJ,hh,?_⟩
  intro z hz
  have hm : (x,y) ∈ ball (0:ℝ × ℝ) U.r := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (hi hx) (hj hy)
  have ht : arcTime U x y z ∈ ball 0 U.r := by
    apply ha U hu (x,y) (ball_subset_closedBall hm)
    apply ball_subset_ball hn
    rw [mem_ball,Prod.dist_eq,dist_self]
    exact max_lt (hi' hz) hd
  have hl : ((z,y),arcTime U x y z) ∈ ball (0:Coordinates) U.r := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq]
    exact max_lt (max_lt (hi hz) (hj hy)) ht
  have hu' := U.outer (ball_subset_closedBall (ball_subset_ball
    (show U.r ≤ 2*U.r by linarith [U.pos]) hl))
  refine ⟨U.b.map_target hu',?_⟩
  change U.b (U.b.symm ((z,y),arcTime U x y z)) ∈ ball 0 U.r
  rwa [U.b.right_inv hu']

end Flows.Anosov.Records

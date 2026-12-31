module

public import Flows.Anosov.RelativeMotion.RelativeSegments

/-! # Rectangles formed by strong lifts -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {x y r C c d : ℝ} {J : Set ℝ} {n : ℕ}

/-- Lifted point.
Use the unstable lift before taking the stable side. -/
def lifted (U : Box A) (x y u z : ℝ) :=
  U.b.symm ((u,z),A.advance U.b (u,y) (u,z) (arcTime U x y u))

/-- Lifted rectangle.
Require the necessary segments for all pairs of labels. -/
structure Lifted (U : Box A) (x y c d : ℝ) (J : Set ℝ) (r : ℝ) : Prop where
  first : x ∈ Icc c d
  second : y ∈ J
  horizontal : Icc c d ⊆ ball (0:ℝ) U.r
  vertical : J ⊆ ball (0:ℝ) U.r
  fits : ∀ u ∈ Icc c d, ∀ v ∈ Icc c d, ∀ z ∈ J, ∀ w ∈ J,
    Segments U r (x,y) (u,y) (u,z) (u,w) ∧ Segments U r (x,y) (u,y) (v,y) (v,y)

/-- Recovery of the unstable arc.
Keep the second label fixed. -/
theorem lifted_arc (U : Box A) (x y u : ℝ) : lifted U x y u y = arc U x y u := by
  simp [lifted,arc,advance,height,integral_y]

/-- Initial point.
Read the two reference labels on the disk. -/
theorem lifted_disk (U : Box A) (x y : ℝ) : lifted U x y x y = disk U.b (x,y) := by
  simp [lifted_arc,arc,arcTime,advance,height,integral_x,disk]

/-- Core membership.
Place the initial point in the core of its box. -/
theorem core_disk (hx : x ∈ ball (0:ℝ) U.r) (hy : y ∈ ball (0:ℝ) U.r) :
    disk U.b (x,y) ∈ U.core ∧ (U.b (disk U.b (x,y))).2 = 0 := by
  have ht : ((x,y),(0:ℝ)) ∈ U.b.target :=
    U.toWindow.disk_target ⟨subset_closure hx,subset_closure hy⟩
  refine ⟨⟨U.b.map_target ht,?_⟩,congrArg Prod.snd (U.b.right_inv ht)⟩
  change U.b (U.b.symm ((x,y),0)) ∈ ball 0 U.r
  rw [U.b.right_inv ht,mem_ball,Prod.dist_eq,Prod.dist_eq]
  exact max_lt (max_lt hx hy) (by change dist (0:ℝ) 0 < _; rw [dist_self]; exact U.pos)

/-- Outer membership.
Place the lifted unstable arc in the outer box. -/
theorem Lifted.outer (h : Lifted U x y c d J r) {u : ℝ} (hu : u ∈ Icc c d) :
    arc U x y u ∈ U.outerBox := by
  have hm : ((u,y),arcTime U x y u) ∈ closedBall 0 (2*U.r) :=
    (h.fits _ hu _ hu _ h.second _ h.second).1.1
  have hp := U.outer hm
  refine ⟨U.b.map_target hp,?_⟩
  change U.b (U.b.symm ((u,y),arcTime U x y u)) ∈ closedBall 0 (2*U.r)
  rwa [U.b.right_inv hp]

/-- Slice of a lifted rectangle.
Use the terminal and initial length bounds for its two sides. -/
theorem Lifted.slice (h : Lifted U x y c d J r) (hC : 0 < C)
    (hc : ∀ p ∈ U.outerBox, Compares A U.b C p)
    (hb : ∀ p ∈ arc U x y '' Icc c d, (d-c) * A.un n p ≤ r/C) :
    ∃ R : Slice U n r, R.I = Icc c d ∧ R.J = J ∧ R.point = lifted U x y ∧
      R.point R.x₀ R.y₀ = disk U.b (x,y) := by
  have hx := h.horizontal h.first
  have hy := h.vertical h.second
  refine ⟨⟨_,_,lifted U x y,x,y,h.first,h.second,?_,?_,?_,?_⟩,
    rfl,rfl,rfl,lifted_disk U x y⟩
  · rw [lifted_disk]
    exact (core_disk hx hy).1
  · intro u hu z hz
    have hi := (h.fits _ hu _ hu _ hz _ hz).1.2.2.1
    exact congrArg Prod.fst (U.b.right_inv hi.last)
  · intro u hu v hv
    rw [lifted_arc,lifted_arc]
    refine final_length hx hy h.horizontal (convex_Icc _ _) hu hv
      (h.fits _ hu _ hv _ h.second _ h.second).2.2.2.1
      (fun z hz => hc _ (h.outer hz)) ?_
    intro z hz
    have ht := (le_div_iff₀ hC).mp (hb _ (mem_image_of_mem _ hz))
    rw [show A.un n (arc U x y z) * (C * |v-u|) =
      |v-u| * A.un n (arc U x y z) * C by ring]
    have hh : |v-u| ≤ d-c := abs_le.mpr ⟨by linarith [hu.2,hv.1],by linarith [hu.1,hv.2]⟩
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
      (A.factor_pos A.unstable_line n _).le) hC.le).trans ht
  intro u hu z hz w hw
  obtain ⟨hi,hs⟩ := (h.fits _ hu _ hu _ hz _ hw).1.2.2.2
  obtain ⟨γ,hg,h₀,h₁,hl⟩ := speed_arc U.adapted hi hs rfl
  refine ⟨γ,hg,h₀,?_,hl⟩
  have g := U.toWindow.heights.regular
  have he : A.advance U.b (u,z) (u,w) (A.advance U.b (u,y) (u,z) (arcTime U x y u)) =
      A.advance U.b (u,y) (u,w) (arcTime U x y u) := by
    simp only [advance,height,integral_y]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (g.vertical u (h.horizontal hu) y hy z (h.vertical hz))
      (g.vertical u (h.horizontal hu) z (h.vertical hz) w (h.vertical hw))]
    ring
  exact h₁.trans (by
    change U.b.symm ((u,w),A.advance U.b (u,z) (u,w)
      (A.advance U.b (u,y) (u,z) (arcTime U x y u))) = _
    rw [he]
    rfl)

end Flows.Anosov.Relative

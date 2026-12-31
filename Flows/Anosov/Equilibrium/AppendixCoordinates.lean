module

public import Flows.Anosov.Equilibrium.AppendixTracking

/-! # Tracked plaque coordinates on every sufficiently small box -/

@[expose] public section
open Set MeasureTheory Real Metric
noncomputable section
namespace Flows.Anosov.Transverse
open Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {x y : ℝ}

/-- Disk and square bounds.
Choose an upper bound for the radius using only the adapted chart. -/
theorem small_square {b : Chart M} (hb : A.Adapted b) (hz : (0 : Coordinates) ∈ b.target) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ U : Passage.Box A, U.b = b → 2*U.r < δ →
      ∀ p ∈ labels U ×ˢ labels U, ∀ q ∈ labels U ×ˢ labels U,
        dist p q ≤ 1 ∧ dist (disk U.b p) (disk U.b q) ≤ L * dist p q := by
  obtain ⟨L,r,hL,hr,h⟩ := Heights.chart_bound hb hz
  refine ⟨min r (1/2),L,lt_min hr (by norm_num),hL,?_⟩
  intro U hu hd p hp q hq
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd
  have hl (x : ℝ × ℝ) (hx : x ∈ labels U ×ˢ labels U) : dist x 0 ≤ 2*U.r :=
    label_square hx.1 hx.2
  have ht (x : ℝ × ℝ) (hx : x ∈ labels U ×ˢ labels U) : (x,(0:ℝ)) ∈ ball (0:Coordinates) r := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt ((hl _ hx).trans_lt h₁) (by simpa using hr)
  refine ⟨(dist_triangle_right p q 0).trans (by linarith [hl p hp,hl q hq]),?_⟩
  rw [hu]
  have hh := h _ (ht p hp) _ (ht q hq)
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at hh
  exact hh

/-- Common exponent for the shift and the unstable origin.
Combine the regularity of the two heights with the metric estimate on the disk. -/
theorem origin_variation (U : Passage.Box A) {L : ℝ} (hL : 0 < L)
    (hd : ∀ p ∈ labels U ×ˢ labels U, ∀ q ∈ labels U ×ˢ labels U,
      dist p q ≤ 1 ∧ dist (disk U.b p) (disk U.b q) ≤ L * dist p q) :
    let H := outer_origin U
    ∃ β C : ℝ, (0 < β ∧ β ≤ 1) ∧ 0 ≤ C ∧ ∀ p ∈ labels U ×ˢ labels U,
      ∀ q ∈ labels U ×ˢ labels U,
      |-H.D p.1 p.2 - -H.D q.1 q.2| ≤ C * dist p q ^ β ∧
      dist (H.oU p.1 p.2) (H.oU q.1 q.2) ≤ C * dist p q ^ β := by
  intro H
  let S := labels U ×ˢ labels U
  have hc : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨α,K,hα,hK,hk⟩ := holder_origin H hc
  obtain ⟨γ,hγ,h⟩ := Heights.holder A
  obtain ⟨W,hW,hw⟩ := h H hc
  let β := min 1 (min α γ)
  have hb : 0 < β := lt_min one_pos (lt_min hα hγ)
  have hb' : β ≤ 1 := min_le_left _ _
  let G := max L K
  have hg := hL.trans_le (le_max_left L K)
  have hp (x) (hx : x ∈ S) (y) (hy : y ∈ S) {a : ℝ} (ha : β ≤ a) :
      dist x y ^ a ≤ dist x y ^ β :=
    rpow_le_rpow_of_exponent_ge' dist_nonneg (hd x hx y hy).1 hb.le ha
  obtain ⟨D,hD,h'⟩ := moved_bound (U := S) (p := disk U.b) (s := Function.uncurry H.u)
    (β := β) (C := G) A (fun _ hx => (outer_times hx.1 hx.2).1)
    (fun x hx y hy => (hk x hx y hy).trans (mul_le_mul (le_max_right _ _)
      (hp x hx y hy ((min_le_right _ _).trans (min_le_left _ _))) (by positivity) hg.le))
    (fun x hx y hy => (hd x hx y hy).2.trans (mul_le_mul (le_max_left _ _)
      (by simpa using hp x hx y hy hb') dist_nonneg hg.le))
  refine ⟨β,max W D,⟨hb,hb'⟩,hW.le.trans (le_max_left _ _),?_⟩
  intro x hx y hy
  rw [neg_sub_neg,abs_sub_comm]
  exact ⟨(hw x hx y hy).trans (mul_le_mul (le_max_left _ _)
    (hp x hx y hy ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)
    (hW.le.trans (le_max_left _ _))),
    (h' x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-- Tracked coordinates in an adapted chart.
Choose the initial transverse arcs through the center and the negative circuit as the shift. -/
theorem outer_coordinates {b : Chart M} (hb : A.Adapted b)
    (hz : (0 : Coordinates) ∈ b.target) :
    ∃ δ > 0, ∀ U : Passage.Box A, U.b = b → 2*U.r < δ →
      let H := outer_origin U
      ∃ β a C R : ℝ, PlaqueCoordinates A (labels U ×ˢ labels U)
        (fun x => H.oU x.1 0) (fun x => H.oU 0 x.2) (Function.uncurry H.oU)
        (fun x => -H.D x.1 x.2) β a C 4 R := by
  obtain ⟨δ,L,hδ,hL,h⟩ := small_square hb hz
  refine ⟨δ,hδ,?_⟩
  intro U hu hd H
  obtain ⟨β,C,hβ,hC,g⟩ := origin_variation U hL (h U hu hd)
  obtain ⟨a,R,ha,hR,k⟩ := outer_tracking U
  have h₀ : (0:ℝ) ∈ labels U := mem_closedBall_self (by linarith [U.pos])
  refine ⟨β,a,C,R,hβ,ha,hC,by norm_num,hR.le,?_,fun x hx y hy => (g x hx y hy).1,
    ?_,?_,fun x hx y hy => (g x hx y hy).2,fun _ hx => (k _ hx.1 _ hx.2).1,
    fun _ hx => (k _ hx.1 _ hx.2).2⟩
  · intro x hx
    rw [abs_neg]
    exact (outer_times hx.1 hx.2).2
  · intro x hx y hy
    refine (g (x.1,0) ⟨hx.1,h₀⟩ (y.1,0) ⟨hy.1,h₀⟩).2.trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow dist_nonneg ?_ hβ.1.le) hC)
    rw [Prod.dist_eq,Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    exact le_max_left _ _
  intro x hx y hy
  refine (g (0,x.2) ⟨h₀,hx.2⟩ (0,y.2) ⟨h₀,hy.2⟩).2.trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow dist_nonneg ?_ hβ.1.le) hC)
  rw [Prod.dist_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  exact le_max_right _ _

end Flows.Anosov.Transverse

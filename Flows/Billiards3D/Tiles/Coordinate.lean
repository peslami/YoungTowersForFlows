import Flows.Billiards3D.Rectangles.Statement

/-! # Uniform comparison of section distances in a small cube -/

open MeasureTheory Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}
  {K κ e : ℝ}

/-- Metric bounds after the local affine change. -/
theorem Chart.compare (U : Chart S K) (hK : 1 ≤ K) (f : Local K)
    {p q : M} (hp : p ∈ U.domain ∩ surface S) (hq : q ∈ U.domain ∩ surface S) :
    dist (f.coord (U.coord p)) (f.coord (U.coord q)) ≤ K^2 * dist p q ∧
    dist p q ≤ K^2 * dist (f.coord (U.coord p)) (f.coord (U.coord q)) := by
  have he : dist (f.coord (U.coord p)) (f.coord (U.coord q)) =
      ‖f.linear (U.coord p - U.coord q)‖ := by
    rw [dist_eq_norm,Local.coord,Local.coord,← map_sub,sub_sub_sub_cancel_right]
  obtain ⟨h₁,h₂⟩ := U.bound p hp q hq
  have hk := zero_le_one.trans hK
  rw [dist_eq_norm] at h₁
  rw [dist_eq_norm (U.coord p)] at h₂
  rw [he,sq,mul_assoc,mul_assoc]
  exact ⟨(f.upper _).trans (mul_le_mul_of_nonneg_left h₁ hk),
    h₂.trans (mul_le_mul_of_nonneg_left (f.lower _) hk)⟩

/-- The constant in the metric comparison.
Only the common metric and approximation constant enters this expression. -/
def C₈ (K : ℝ) := K^4 + 4*K^3

/-- C₈ pos. -/
theorem C₈_pos (hK : 1 ≤ K) : 0 < C₈ K := by
  have := zero_lt_one.trans_le hK
  unfold C₈
  positivity

namespace Block
variable {A : Block S} {U : Chart S K} {H : A.I × A.J → ℝ} {p : Coordinates}

/-- The distance comparison for every pair of pasts.
The same first coordinates serve throughout the product of both projections. -/
theorem SmallCube.distance (h : A.SmallCube H U κ e p) (hK : 1 ≤ K) (he : 0 < e) :
    let B := {z | U.coord (A.point z) ∈ cube p e}
    let I := Prod.fst '' B
    let J := Prod.snd '' B
    ∀ x ∈ I, ∀ x' ∈ I, ∀ y ∈ J, ∀ v ∈ J,
      dist (A.point (x,v)) (A.point (x',v)) ≤
        C₈ K * (dist (A.point (x,y)) (A.point (x',y)) + e^(1+κ)) := by
  intro B I J x hx x' hx' y hy v hv
  obtain ⟨f,X,Y,_,_,_,_,hc,_⟩ := h
  let F (x : A.I) (y : A.J) := f.coord (U.coord (A.point (x,y)))
  have h₀ (x) (hx : x ∈ I) (y) (hy : y ∈ J) :
      A.point (x,y) ∈ U.domain ∩ surface S :=
    ⟨(hc x hx y hy).1, regular_subset S (A.inside (A.chart (x,y)).property)⟩
  have h₁ := (U.compare hK f (h₀ x hx y hy) (h₀ x' hx' y hy)).1
  have h₂ := (U.compare hK f (h₀ x hx v hv) (h₀ x' hx' v hv)).2
  have hx₀ (z : A.J) : dist (X x,Y z) (X x',Y z) = dist (X x) (X x') := by
    simp only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  have hy₁ := dist_triangle4 (X x,Y y) (F x y) (F x' y) (X x',Y y)
  rw [hx₀,dist_comm (X x,Y y)] at hy₁
  have hv₁ := dist_triangle4 (F x v) (X x,Y v) (X x',Y v) (F x' v)
  rw [hx₀,dist_comm (X x',Y v)] at hv₁
  have h₃ : dist (F x v) (F x' v) ≤ K^2 * dist (A.point (x,y)) (A.point (x',y)) +
      4*K*e^(1+κ) := by
    unfold F at *
    linarith only [h₁,hy₁,hv₁,(hc x hx y hy).2,(hc x' hx' y hy).2,
      (hc x hx v hv).2,(hc x' hx' v hv).2]
  refine (h₂.trans (mul_le_mul_of_nonneg_left h₃ (sq_nonneg K))).trans ?_
  unfold C₈
  have hk := zero_le_one.trans hK
  have ha : 0 ≤ K^4 * e^(1+κ) := by positivity
  have hb : 0 ≤ 4*K^3 * dist (A.point (x,y)) (A.point (x',y)) := by positivity
  linarith only [ha,hb]

end Block
end Flows.Billiards3D.Section

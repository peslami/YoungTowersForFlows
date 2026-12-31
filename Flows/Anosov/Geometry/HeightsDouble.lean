module

public import Flows.Anosov.Geometry.HeightsCompact
public import Flows.Anosov.Geometry.HeightsOrigins

/-! # Doubling the length bound for parallel sides -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Flow.Heights
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M} {α B C : ℝ}
    {u v u' v' : ℝ × ℝ} (R : Heights A b)

/-- Midpoints in the rectangle.
Use convexity of each coordinate interval. -/
theorem mid (hu : u ∈ R.I ×ˢ R.J) (hv : v ∈ R.I ×ˢ R.J) :
    midpoint ℝ u v ∈ R.I ×ˢ R.J :=
  ((convex_iff_ordConnected.mpr R.first).prod
    (convex_iff_ordConnected.mpr R.second)).midpoint_mem hu hv

/-- Subdivision of an axial segment.
Split its signed integral at the midpoint. -/
theorem split (hu : u ∈ R.I ×ˢ R.J) (hv : v ∈ R.I ×ˢ R.J)
    (he : v.1 = u.1 ∨ v.2 = u.2) :
    A.advance b u v 0 = A.advance b u (midpoint ℝ u v) 0 +
      A.advance b (midpoint ℝ u v) v 0 := by
  rcases u with ⟨x,y⟩
  rcases v with ⟨x',y'⟩
  change x' = x ∨ y' = y at he
  have hm := R.mid hu hv
  have e : midpoint ℝ (x,y) (x',y') = (midpoint ℝ x x',midpoint ℝ y y') := rfl
  rw [e] at hm ⊢
  rcases he with rfl|rfl
  · simp only [midpoint_self,advance,height,integral_y,zero_sub]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (R.regular.vertical _ hu.1 _ hu.2 _ hm.2) (R.regular.vertical _ hu.1 _ hm.2 _ hv.2)]
    ring
  simp only [midpoint_self,advance,height,integral_x,zero_sub]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (R.regular.horizontal _ hu.1 _ hm.1 _ hu.2) (R.regular.horizontal _ hm.1 _ hv.1 _ hu.2)]
  ring

/-- Parallel subsegments.
The midpoint construction retains the fixed labels. -/
theorem parallel_mid (he : Parallel u v u' v') :
    Parallel u (midpoint ℝ u v) u' (midpoint ℝ u' v') ∧
    Parallel (midpoint ℝ u v) v (midpoint ℝ u' v') v' := by
  have e (p q : ℝ × ℝ) : midpoint ℝ p q = (midpoint ℝ p.1 q.1,midpoint ℝ p.2 q.2) := rfl
  rw [e u v,e u' v']
  rcases he with ⟨h,k⟩|⟨h,k⟩
  · exact ⟨Or.inl (by simp [h,k]),Or.inl (by simp [h,k])⟩
  exact ⟨Or.inr (by simp [h,k]),Or.inr (by simp [h,k])⟩

/-- Doubling the length bound.
Apply the estimates to both halves and add the errors. -/
theorem double (h : SideEstimate A b (R.I ×ˢ R.J) α B C) :
    SideEstimate A b (R.I ×ˢ R.J) α (2*B) (2*C) := by
  intro u hu v hv u' hu' v' hv' hp ha ha' d hx hy
  have half {x y : ℝ × ℝ} (h : dist x y ≤ 2*B) :
      dist x (midpoint ℝ x y) ≤ B ∧ dist (midpoint ℝ x y) y ≤ B := by
    rw [dist_left_midpoint,dist_midpoint_right,Real.norm_of_nonneg zero_le_two]
    constructor <;> linarith
  have hm := R.mid hu hv
  have hm' := R.mid hu' hv'
  have hd : dist (midpoint ℝ u v) (midpoint ℝ u' v') ≤ d :=
    (dist_midpoint_midpoint_le _ _ _ _).trans (by linarith)
  have hl := h _ hu _ hm _ hu' _ hm' (parallel_mid hp).1 (half ha).1 (half ha').1 d hx hd
  have hr := h _ hm _ hv _ hm' _ hv' (parallel_mid hp).2 (half ha).2 (half ha').2 d hd hy
  rw [R.split hu hv (hp.imp And.left And.left),R.split hu' hv' (hp.imp And.right And.right),
    add_sub_add_comm,mul_assoc,two_mul]
  exact (abs_add_le _ _).trans (add_le_add hl hr)

end Flows.Anosov.Flow.Heights

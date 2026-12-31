module

public import Flows.Anosov.RelativeMotion.RelativeReadSign
public import Flows.Anosov.Plante.CircuitLocal

/-! # Effects of the two coordinate orders -/

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
variable {f g : ℝ → ℝ} {I J : Set ℝ} {x y a b c d σ τ : ℝ}

/-- Side order.
Record strict monotonicity and its associated sign. -/
def SideOrder (f : ℝ → ℝ) (I : Set ℝ) (σ : ℝ) :=
  (σ = 1 ∧ StrictMonoOn f I) ∨ (σ = -1 ∧ StrictAntiOn f I)

/-- Injectivity.
Use strict monotonicity in either direction. -/
theorem SideOrder.inj (h : SideOrder f I σ) : InjOn f I := by
  exact h.elim (fun e => e.2.injOn) (fun e => e.2.injOn)

/-- Local sign.
Keep the derivative away from zero on a neighborhood. -/
theorem side_order (hf : ContDiffAt ℝ 1 f x) (hn : deriv f x ≠ 0) :
    ∃ r > 0, SideOrder f (ball x r) (Real.sign (deriv f x)) := by
  have hc : ContinuousAt (deriv f) x := (hf.derivWithin (m := 0) (by simp)).continuousAt
  rcases hn.lt_or_gt with h|h
  · obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (hc (gt_mem_nhds h))
    have hd (t) (ht : t ∈ ball x r) : deriv f t < 0 := he ht
    refine ⟨r,hr,.inr ⟨Real.sign_of_neg h,strictAntiOn_of_deriv_neg (convex_ball _ _) ?_ ?_⟩⟩
    · exact fun t ht =>
        (differentiableAt_of_deriv_ne_zero (hd t ht).ne).continuousAt.continuousWithinAt
    exact fun t ht => hd t (interior_subset ht)
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (hc (lt_mem_nhds h))
  have hd (t) (ht : t ∈ ball x r) : 0 < deriv f t := he ht
  refine ⟨r,hr,.inl ⟨Real.sign_of_pos h,strictMonoOn_of_deriv_pos (convex_ball _ _) ?_ ?_⟩⟩
  · exact fun t ht =>
      (differentiableAt_of_deriv_ne_zero (hd t ht).ne').continuousAt.continuousWithinAt
  exact fun t ht => hd t (interior_subset ht)

/-- Range of a side.
Order the endpoints of its image. -/
theorem SideOrder.range (h : SideOrder f I σ) (hf : ContinuousOn f I)
    (hi : Icc a b ⊆ I) (hab : a < b) :
    min (f a) (f b) < max (f a) (f b) ∧
    f '' Icc a b = Icc (min (f a) (f b)) (max (f a) (f b)) := by
  have ha := hi (left_mem_Icc.mpr hab.le)
  have hb := hi (right_mem_Icc.mpr hab.le)
  rcases h with ⟨_,h⟩|⟨_,h⟩
  · have he := h ha hb hab
    rw [min_eq_left he.le,max_eq_right he.le]
    exact ⟨he,(hf.mono hi).image_Icc_of_monotoneOn hab.le (h.monotoneOn.mono hi)⟩
  have he := h ha hb hab
  rw [min_eq_right he.le,max_eq_left he.le]
  exact ⟨he,(hf.mono hi).image_Icc_of_antitoneOn hab.le (h.antitoneOn.mono hi)⟩

/-- Circuit orientation.
Apply the two signs when reordering the image intervals. -/
theorem SideOrder.time (ω : Circulation.Form) (h : SideOrder f I σ) (k : SideOrder g J τ)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ J) (hd : d ∈ J) (hab : a < b) (hcd : c < d) :
    σ * τ * ω.time (f a) (f b) (g c) (g d) =
      ω.time (min (f a) (f b)) (max (f a) (f b)) (min (g c) (g d)) (max (g c) (g d)) := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rcases k with ⟨rfl,k⟩|⟨rfl,k⟩ <;>
    have e := (h ha hb hab).le <;> have i := (k hc hd hcd).le
  · simp [min_eq_left e,max_eq_right e,min_eq_left i,max_eq_right i]
  · rw [min_eq_left e,max_eq_right e,min_eq_right i,max_eq_left i,ω.reverse_y (f a) (f b) (g c)]
    ring
  · rw [min_eq_right e,max_eq_left e,min_eq_left i,max_eq_right i,ω.reverse_x (f a)]
    ring
  rw [min_eq_right e,max_eq_left e,min_eq_right i,max_eq_left i,ω.reverse_x (f a),
    ω.reverse_y (f a) (f b) (g c)]
  ring

end Flows.Anosov.Relative

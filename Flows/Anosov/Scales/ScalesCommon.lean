module

public import Flows.Anosov.Scales.ScalesTwoSides

/-! # Common parameters for paired projections -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n : ℕ} {l l' x y z u : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

/-- Stable diameter.
Bound all stable distances in a tracked band. -/
theorem Band.stable_diameter (Q : Band P n l) (hy : y ∈ Icc Q.c Q.d)
    (hu : u ∈ Icc Q.c Q.d) : |u-y| ≤ 4 := by
  have ha := Q.first.ge (left_mem_Icc.mpr Q.hor.le)
  have hi := (full_start (P := P) Q.track ha (Q.second hy)).2
  have hj := (full_start (P := P) Q.track ha (Q.second hu)).2
  rw [← Real.dist_eq]
  exact (dist_triangle_right u y 0).trans
    ((add_le_add (mem_closedBall.mp hj) (mem_closedBall.mp hi)).trans (by linarith [Q.U.size]))

/-- Smaller exponent.
Compare powers over the entire bounded range. -/
theorem smaller_power {r η α : ℝ} (hr : 0 ≤ r) (hu : r ≤ 4)
    (he : 0 < η) (h : η ≤ α) (ha : α ≤ 1) : r^α ≤ 4*r^η := by
  rcases hr.eq_or_lt with h₀ | h₀
  · rw [← h₀,zero_rpow he.ne',zero_rpow (he.trans_le h).ne',mul_zero]
  have hb : r^(α-η) ≤ 4 := by
    refine (rpow_le_rpow hr hu (sub_nonneg.mpr h)).trans ?_
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (by linarith : α-η ≤ 1)).trans_eq (rpow_one _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (rpow_nonneg hr η))
  rw [← rpow_add h₀,sub_add_cancel]

/-- Uniform projection bound.
Lower both exponents at the same time. -/
theorem smaller_projection {r s η α H K w v : ℝ} (hr : 0 ≤ r) (hu : r ≤ 4)
    (hs : 0 ≤ s) (ht : s ≤ 4) (he : 0 < η) (h : η ≤ α) (ha : α ≤ 1)
    (hH : 0 ≤ H) (hK : H ≤ K) (hw : 0 ≤ w)
    (hv : |v| ≤ H*w*r^α*s^α) :
    |v| ≤ (16*K)*w*r^η*s^η := by
  have h₁ := smaller_power hr hu he h ha
  have h₂ := smaller_power hs ht he h ha
  have hk := hH.trans hK
  refine hv.trans ((show H*w*r^α*s^α ≤ K*w*(4*r^η)*(4*s^η) by gcongr).trans_eq ?_)
  ring

/-- Larger weight bound.
Enlarge the logarithmic bound uniformly. -/
theorem enlarge {D E : ℝ} {J : Set ℝ} {w : ℝ → ℝ} (hw : Weight J D w)
    (h : D ≤ E) : Weight J E w := by
  refine ⟨hw.interval,hw.continuous,?_⟩
  intro x hx
  exact ⟨(exp_le_exp.mpr (neg_le_neg h)).trans (hw.range x hx).1,
    (hw.range x hx).2.trans (exp_le_exp.mpr h)⟩

/-- Lower widths.
Use the two positive terminal widths. -/
theorem Paired.cutoffs (h : Paired Q R) :
    l ≤ R.d-R.c ∧ l' ≤ Q.d-Q.c := by
  have hx := h.forward (left_mem_Icc.mpr Q.hor.le)
  have hz := h.forward (right_mem_Icc.mpr Q.hor.le)
  have back {v : ℝ} (hv : v ∈ Icc R.a R.b) : coord R.S.f n v ∈ Icc Q.c Q.d := by
    rw [← h.vertical] at hv
    obtain ⟨v,hv,rfl⟩ := hv
    rwa [h.second.eq hv]
  have hy := back (left_mem_Icc.mpr R.hor.le)
  have hu := back (right_mem_Icc.mpr R.hor.le)
  constructor
  · exact Q.reached.trans (abs_le.mpr ⟨by linarith [hz.1,hx.2],by linarith [hz.2,hx.1]⟩)
  exact R.reached.trans (abs_le.mpr ⟨by linarith [hu.1,hy.2],by linarith [hu.2,hy.1]⟩)

end Flows.Anosov.Scales

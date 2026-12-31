module

public import Flows.Anosov.RelativeMotion.RelativeDiskIntegral
public import Flows.Anosov.RelativeMotion.RelativeWitness

/-! # Geometric Jacobian series on a reference arc -/

@[expose] public section
open Set Metric MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {U : Passage.Box A} {P : Parameters A} {x y q : ℝ}

/-- Height bound.
Use two short lifts within the outer disk. -/
theorem arc_height (hx : x ∈ ball (0:ℝ) U.r) (hy : y ∈ ball (0:ℝ) U.r) :
    |U.toWindow.heights.u x y| < 2 := by
  have h₀ : (0:ℝ × ℝ) ∈ closedBall 0 (2*U.r) := mem_closedBall_self (by linarith [U.pos])
  have h₁ := U.toWindow.closed (z := (0,y))
    ⟨subset_closure (mem_ball_self U.pos),subset_closure hy⟩
  have h₂ := U.toWindow.closed (z := (x,y)) ⟨subset_closure hx,subset_closure hy⟩
  have hf := (U.short ((0,0):ℝ × ℝ) h₀ (0,y) h₁).2
  have hg := (U.short (0,y) h₁ (x,y) h₂).2
  have he : U.toWindow.heights.u x y =
      A.advance U.b (0,0) (0,y) 0 + A.advance U.b (0,y) (x,y) 0 := by
    simp only [advance,height,integral_x,integral_y]
    rw [sub_eq_add_neg (0:ℝ),sub_eq_add_neg (0:ℝ)]
    simp only [Heights.u,Heights.Window.heights,Circulation.Form.unstableOrigin]
    ring
  rw [he]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Time translation.
Compare the reference point with its projection. -/
theorem Parameters.arc_jac (P : Parameters A) (h : Reference A V) (T : ℝ) :
    ∃ K > 0, ∀ R : TestArc P, |R.s| ≤ T → ∀ x ∈ R.I, ∀ t : ℝ,
      h.jac t (R.point x) ≤ K * h.jac t (disk R.U.b (x,R.y)) := by
  obtain ⟨K,hK,hk⟩ := h.shift_jac (T+2)
  refine ⟨K,hK,?_⟩
  intro R hs x hx t
  have hy := R.full (Ioo_subset_Icc_self (R.inside R.label))
  have hu := arc_height (U := R.U) (R.inner hx) hy
  let u := R.s + R.U.toWindow.heights.u x R.y
  have ht : |-u| ≤ T+2 := by
    rw [abs_neg]
    exact (abs_add_le _ _).trans (add_le_add hs hu.le)
  rw [R.point_eq]
  have hh := hk _ ht t (A.act u (disk R.U.b (x,R.y)))
  rw [A.add,neg_add_cancel,A.zero] at hh
  exact hh

/-- Summability along a reference arc.
Transfer the integral bound to the strong unstable origin. -/
theorem Parameters.arc_series (P : Parameters A) (h : Reference A V) (U : Passage.Box A)
    (T : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (hu : U ∈ P.s) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ R : TestArc P, R.U = U → |R.s| ≤ T →
      (∫⁻ x in R.I, ∑' i : ℕ, ENNReal.ofReal (q^i * h.jac i (R.point x))) ≤ C ∧
      ∀ᵐ x ∂volume.restrict R.I, Summable (fun i : ℕ => q^i * h.jac i (R.point x)) := by
  obtain ⟨K,hK,hk⟩ := P.arc_jac h T
  obtain ⟨B,hB,hb⟩ := P.disk_series h hu hq hq'
  refine ⟨ENNReal.ofReal K * B,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB,?_⟩
  rintro R rfl hs
  have hy := R.full (Ioo_subset_Icc_self (R.inside R.label))
  obtain ⟨hi,ha⟩ := hb R.y hy
  have he (x) (hx : x ∈ R.I) (i : ℕ) : q^i * h.jac i (R.point x) ≤
      K * (q^i * h.jac i (disk R.U.b (x,R.y))) := by
    rw [mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (hk R hs x hx i) (pow_nonneg hq _)
  constructor
  · refine le_trans ?_ (mul_le_mul_right ((lintegral_mono_set R.inner).trans hi) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' R.first.measurableSet
    intro x hx
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro i
    dsimp only
    rw [← ENNReal.ofReal_mul hK.le]
    exact ENNReal.ofReal_le_ofReal (he x hx i)
  filter_upwards [ae_mono (Measure.restrict_mono R.inner le_rfl) ha,
    ae_restrict_mem R.first.measurableSet] with x hx hx'
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg hq _) (h.jac_pos _ _).le)
    (he x hx') (hx.mul_left K)

end Flows.Anosov.Relative

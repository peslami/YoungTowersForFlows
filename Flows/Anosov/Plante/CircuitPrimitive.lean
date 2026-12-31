module

public import Flows.Anosov.Plante.CircuitLocal
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-! # A continuously differentiable primitive for a closed form -/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Circulation.Form

variable (ω : Form) (I J : Set ℝ)

/-- Continuous coefficients.
Require continuity of both coefficients on the coordinate rectangle. -/
structure ContinuousCoefficients : Prop where
  first : ContinuousOn (Function.uncurry ω.P) (I ×ˢ J)
  second : ContinuousOn (Function.uncurry ω.Q) (I ×ˢ J)

/-- Linear form in coordinates.
Pair the coefficients with the two entries of a tangent vector. -/
def linear (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ω.P z.1 z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
  ω.Q z.1 z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

variable {ω I J}

/-- Continuity of the linear form.
Use the fixed coordinate projections. -/
theorem ContinuousCoefficients.continuous (h : ω.ContinuousCoefficients I J) :
    ContinuousOn ω.linear (I ×ˢ J) :=
  (h.first.smul continuousOn_const).add (h.second.smul continuousOn_const)

/-- Integrability of the coefficients on segments.
Restrict continuous functions to the corresponding closed intervals. -/
theorem ContinuousCoefficients.regular (h : ω.ContinuousCoefficients I J) (hI : OrdConnected I) (hJ : OrdConnected J) :
    ω.Regular I J := by
  constructor
  · intro x hx x' hx' y hy
    exact (h.first.comp (continuousOn_id.prodMk (continuousOn_const (c := y)))
      (fun _ ht => ⟨hI.uIcc_subset hx hx' ht,hy⟩)).intervalIntegrable
  · intro x hx y hy y' hy'
    exact (h.second.comp ((continuousOn_const (c := x)).prodMk continuousOn_id)
      (fun _ ht => ⟨hx,hJ.uIcc_subset hy hy' ht⟩)).intervalIntegrable

/-- Error in one coordinate integral.
Estimate the deviation from a constant integrand by its uniform bound times length. -/
theorem error {f : ℝ → ℝ} {a b k ε : ℝ} (hi : IntervalIntegrable f volume a b)
    (h : ∀ t ∈ uIcc a b, |f t-k| ≤ ε) :
    |(∫ t in a..b, f t) - k * (b-a)| ≤ ε * |b-a| := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun t => f t - k) (C := ε)
    (fun t ht => by rw [Real.norm_eq_abs]; exact h t (uIoc_subset_uIcc ht))
  rwa [intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a),Real.norm_eq_abs] at hh

/-- Derivative of the primitive.
Approximate the two increments using continuity at the initial point. -/
theorem Closed.derivative (h : ω.Closed I J) (hc : ω.ContinuousCoefficients I J)
    (hI : OrdConnected I) (hJ : OrdConnected J) (ho : IsOpen (I ×ˢ J))
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ J) {z : ℝ × ℝ} (hz : z ∈ I ×ˢ J) :
    HasFDerivAt (ω.primitive a b) (ω.linear z) z := by
  obtain ⟨x,y⟩ := z
  have hr := hc.regular hI hJ
  have hn := ho.mem_nhds hz
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have he := half_pos hε
  obtain ⟨d,hd,hp⟩ := Metric.continuousAt_iff.mp (hc.first.continuousAt hn) _ he
  obtain ⟨r,hr',hq⟩ := Metric.continuousAt_iff.mp (hc.second.continuousAt hn) _ he
  filter_upwards [hn,Metric.ball_mem_nhds _ hd,Metric.ball_mem_nhds _ hr'] with z hz' h₁ h₂
  obtain ⟨x',y'⟩ := z
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq] at h₁ h₂
  have ep := error (k := ω.P x y) (ε := ε/2) (hr.horizontal x hz.1 x' hz'.1 y hz.2)
    (fun t ht => by
      have hd' := (abs_sub_left_of_mem_uIcc ht).trans_lt (lt_of_le_of_lt (le_max_left _ _) h₁)
      have hh := hp (x := (t,y)) (by rw [Prod.dist_eq,dist_self,Real.dist_eq]; exact max_lt hd' hd)
      rw [Real.dist_eq] at hh
      exact hh.le)
  have eq := error (k := ω.Q x y) (ε := ε/2) (hr.vertical x' hz'.1 y hz.2 y' hz'.2)
    (fun t ht => by
      have hr'' := (abs_sub_left_of_mem_uIcc ht).trans_lt (lt_of_le_of_lt (le_max_right _ _) h₂)
      have hh := hq (x := (x',t)) (by
        rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
        exact max_lt (lt_of_le_of_lt (le_max_left _ _) h₂) hr'')
      rw [Real.dist_eq] at hh
      exact hh.le)
  change ‖ω.primitive a b (x',y') - ω.primitive a b (x,y) -
    (ω.P x y * (x'-x) + ω.Q x y * (y'-y))‖ ≤ ε * ‖((x'-x,y'-y) : ℝ × ℝ)‖
  rw [h.increment hr ha hb hz.1 hz.2 hz'.1 hz'.2,Real.norm_eq_abs,Prod.norm_def,
    Real.norm_eq_abs,Real.norm_eq_abs,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add ep eq).trans ?_)
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) he.le)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) he.le)).trans_eq (by ring)

/-- Regularity of the primitive.
The derivative agrees everywhere on the open rectangle with the given continuous form. -/
theorem Closed.primitive (h : ω.Closed I J) (hc : ω.ContinuousCoefficients I J)
    (hI : OrdConnected I) (hJ : OrdConnected J) (ho : IsOpen (I ×ˢ J))
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ J) :
    ContDiffOn ℝ 1 (ω.primitive a b) (I ×ˢ J) ∧
      ∀ z ∈ I ×ˢ J, fderiv ℝ (ω.primitive a b) z = ω.linear z := by
  have hd (z) (hz : z ∈ I ×ˢ J) := h.derivative hc hI hJ ho ha hb hz
  refine ⟨?_,fun z hz => (hd z hz).fderiv⟩
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) ho).mpr
  refine ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,?_,?_⟩
  · intro he
    exact absurd he (by decide)
  · rw [contDiffOn_zero]
    exact hc.continuous.congr (fun z hz => (hd z hz).fderiv)

end Flows.Anosov.Circulation.Form

module

public import Flows.Anosov.RelativeMotion.RelativeArcStep

/-! # Horizontal differences at a fixed label -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Relative
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {V : Volume M} {h : Reference A V}
    {R : TestArc P} {x G l B p q z t : ℝ} {T : Chain A}

/-- Uniform coefficient bounds.
Bound both coordinate directions in the finite atlas. -/
theorem Parameters.sides_bound (P : Parameters A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U ∈ P.s, ∀ u ∈ labels U, ∀ v ∈ labels U,
      |horizontal U u v| ≤ B ∧ |vertical U u v| ≤ B := by
  obtain ⟨C,hC,hc⟩ := direction_bound P.nonempty (Or.inl rfl : Direction (1,0))
  obtain ⟨D,_,hd⟩ := direction_bound P.nonempty (Or.inr rfl : Direction (0,1))
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro U hU u hu v hv
  unfold horizontal vertical
  rw [abs_neg,abs_neg]
  exact ⟨(hc U hU (u,v) ⟨hu,hv⟩).trans (le_max_left _ _),
    (hd U hU (u,v) ⟨hu,hv⟩).trans (le_max_right _ _)⟩

/-- Integrated series.
Bound the integral over the oriented interval by the Jacobian majorant. -/
theorem TestArc.AtLabel.integrated (hx : R.AtLabel h x G l T)
    (hz : z ∈ R.J) (ht : t ∈ R.J) :
    |∫ v in z..t, T.series (R.W x) x R.y v| ≤
      P.termBound G * (∑' i : ℕ, P.q^i * h.jac i (R.point x)) * |t-z| := by
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv
  rw [← tsum_mul_left]
  have hv' := Ioo_subset_Icc_self (R.inside (R.second.uIcc_subset hz ht (uIoc_subset_uIcc hv)))
  exact tsum_of_norm_bounded (hx.summable.mul_left _).hasSum (fun i => hx.data.term_bound i v hv')

/-- Comparison of ratios.
Normalize by one fixed positive interval. -/
theorem ratio_control {D L J E F b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (he : b * exp (-D) ≤ E)
    (hf : 0 < F) (hf' : F ≤ c * exp D)
    (hL : |L| ≤ 2 * B + J * b) :
    |L / E * F| + J * c ≤
      (2 * B / (b * exp (-D)) * exp D + (exp D / exp (-D) + 1) * J) * c := by
  have hE := lt_of_lt_of_le (by positivity) he
  have h₁ := div_le_div₀ ((abs_nonneg _).trans hL) hL (by positivity) he
  rw [abs_mul,abs_div,abs_of_pos hE,abs_of_pos hf]
  refine (add_le_add_left (mul_le_mul h₁ hf' hf.le
    ((div_nonneg (abs_nonneg _) hE.le).trans h₁)) _).trans_eq ?_
  field_simp
  ring

/-- Horizontal difference.
Apply vanishing to the given interval and the comparison interval. -/
theorem TestArc.AtLabel.horizontal (hx : R.AtLabel h x G l T)
    (hw : ¬ R.detected x (T.linearPart R.U (R.W x) x R.y))
    (hb : ∀ v ∈ R.J, |Relative.horizontal R.U x v| ≤ B)
    (hp : p ∈ R.J) (hq : q ∈ R.J) (hpq : p < q)
    (hz : z ∈ R.J) (ht : t ∈ R.J) (hzt : z < t) :
    |Relative.horizontal R.U x z - Relative.horizontal R.U x t| ≤
      (2 * B / ((q-p) * exp (-P.D)) * exp P.D +
        ((exp P.D / exp (-P.D) + 1) * P.termBound G) *
          (∑' i : ℕ, P.q^i * h.jac i (R.point x))) * (t-z) := by
  let S := T.linearPart R.U (R.W x) x R.y
  let J := P.termBound G * ∑' i : ℕ, P.q^i * h.jac i (R.point x)
  let I := fun a b => ∫ v in a..b, T.series (R.W x) x R.y v
  have hI : |I z t| ≤ J * (t-z) := by
    simpa only [abs_of_pos (sub_pos.mpr hzt)] using hx.integrated hz ht
  have hL : |S p q| ≤ 2 * B + J * (q-p) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (abs_sub _ _).trans ((add_le_add (hb p hp) (hb q hq)).trans_eq (two_mul B).symm)
    simpa only [abs_of_pos (sub_pos.mpr hpq)] using hx.integrated hp hq
  have he : test (R.W x) S z t p q = 0 :=
    by_contra fun he => hw ⟨z,hz,t,ht,hzt,p,hp,q,hq,hpq,he⟩
  have hw' := R.profile.weight ordConnected_Icc hx.inside
  have hf {v} (hv : v ∈ R.J) := Ioo_subset_Icc_self (R.inside hv)
  have ha := hw'.zero_test (hf hz) (hf ht) hzt he
  have hl := (hw'.increasing (hf hp) (hf hq) hpq.le).1
  have hu := (hw'.increasing (hf hz) (hf ht) hzt.le).2
  have hc := ratio_control (sub_pos.mpr hpq) (sub_pos.mpr hzt) hl
    (hw'.positive (hf hz) (hf ht) hzt) hu hL
  rw [← ha] at hc
  have hd : Relative.horizontal R.U x z - Relative.horizontal R.U x t = S z t - I z t :=
    (add_sub_cancel_right _ _).symm
  rw [hd]
  exact (abs_sub _ _).trans ((add_le_add le_rfl hI).trans
    (hc.trans_eq (by dsimp only [J]; rw [mul_assoc (exp P.D / exp (-P.D) + 1)])))

end Flows.Anosov.Relative

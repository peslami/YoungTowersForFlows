module

public import Flows.Framework.Obstructions.ObstructionLaplaceFlight

/-! # Integration in the initial height and the return series -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Tower
variable {P : Type*} [MeasurableSpace P] (D : Suspension P)
    {χ : ℝ → ℝ} {z : ℂ} {F G : P → ℂ}

/-- The complete height integral.
The initial and terminal height integrals can both extend to the real line. -/
theorem flight_height (h : Cutoff χ D.c) (hf : ∀ p, ‖F p‖ ≤ 1) (hG : Measurable G)
    (hg : ∀ p, ‖G p‖ ≤ 1) (hz : 0 < z.re) (p : P) :
    (∫ s in Ico 0 (D.r p), ∫ t in Ici (0 : ℝ), flight D χ F G z (p,s) t) =
      baseline χ z * (F p * G p) + cutoffTransform χ z * cutoffTransform χ (-z) *
        ∑' n, arrivalTerm D.R D.r F G z n p := by
  have hb : Integrable (initialWeight χ z) := (h.integrable_baseline z).integral_prod_left
  have he : (∫ s, initialWeight χ z s) = baseline χ z :=
    (integral_prod _ (h.integrable_baseline z)).symm
  let A := ∑' n, arrivalTerm D.R D.r F G z n p
  have hh : Integrable (fun s : ℝ =>
      cutoffTransform χ z * (Complex.exp (-(-z) * s) * χ s) * A) :=
    ((h.integrable (-z)).const_mul _).mul_const _
  calc
    _ = ∫ s in Ico 0 (D.r p), initialWeight χ z s * (F p * G p) +
        cutoffTransform χ z * (Complex.exp (-(-z) * s) * χ s) * A := by
      apply setIntegral_congr_fun measurableSet_Ico
      exact fun s hs => flight_integral D h hf hG hg hz hs
    _ = _ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
        integral_add (hb.mul_const _) hh,integral_mul_const,he,integral_mul_const,integral_const_mul]
      · rfl
      intro s hs
      have hn : χ s = 0 := by
        by_contra hv
        exact hs ⟨(h.inside hv).1.le,(h.inside hv).2.trans_le (D.lower p)⟩
      have hi : initialWeight χ z s = 0 := by
        apply integral_eq_zero_of_ae
        exact .of_forall fun t => by simp [orderedHeights,indicator,hn]
      simp [hi,hn]

/-- Geometric bound.
Each completed roof contributes at least the lower time bound. -/
theorem arrival_bound (hf : ∀ p, ‖F p‖ ≤ 1) (hg : ∀ p, ‖G p‖ ≤ 1)
    (hz : 0 < z.re) (n : ℕ) (p : P) :
    ‖arrivalTerm D.R D.r F G z n p‖ ≤ Real.exp (-z.re * D.c) ^ n := by
  have he : n * D.c ≤ elapsed D.R D.r (n+1) p := by
    have hh : (n : ℝ) * D.c ≤ elapsed D.R D.r n p := by
      rw [elapsed_eq]
      simpa using Finset.sum_le_sum (s := Finset.range n)
        (f := fun _ => D.c) (g := fun j => D.r (D.R^[j] p)) (fun j _ => D.lower _)
    exact hh.trans ((D.elapsed_strict p).monotone (Nat.le_succ _))
  rw [arrivalTerm,norm_mul,norm_mul]
  refine (mul_le_of_le_one_right (by positivity) (hg _)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans ?_)
  rw [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hz.le)).trans_eq (by ring)

/-- Measurable arrivals. -/
theorem measurable_arrival (hF : Measurable F) (hG : Measurable G) (z : ℂ) (n : ℕ) :
    Measurable (arrivalTerm D.R D.r F G z n) := by
  have ht := measurable_elapsed D.R.measurable D.measurable (n+1)
  unfold arrivalTerm
  exact (hF.mul (Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp ht)))).mul
      (hG.comp (D.R.measurable.iterate _))

/-- Summation on the section.
The same geometric majorant works at every point of the section. -/
theorem arrival_series {m : Measure P} [IsFiniteMeasure m]
    (hF : Measurable F) (hf : ∀ p, ‖F p‖ ≤ 1) (hG : Measurable G) (hg : ∀ p, ‖G p‖ ≤ 1)
    (hz : 0 < z.re) :
    Integrable (fun p => ∑' n, arrivalTerm D.R D.r F G z n p) m ∧
    HasSum (fun n => ∫ p, arrivalTerm D.R D.r F G z n p ∂m)
      (∫ p, ∑' n, arrivalTerm D.R D.r F G z n p ∂m) := by
  let b := Real.exp (-z.re * D.c)
  have hs : Summable (fun n : ℕ => b^n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hz) D.positive))
  have ha (p : P) : Summable (fun n => arrivalTerm D.R D.r F G z n p) :=
    Summable.of_norm_bounded hs (fun n => arrival_bound D hf hg hz n p)
  constructor
  · refine (integrable_const (∑' n : ℕ, b^n)).mono' ?_ (.of_forall fun p => ?_)
    · exact (Measurable.tsum (fun n => measurable_arrival D hF hG z n)).aestronglyMeasurable
    exact (norm_tsum_le_tsum_norm (ha p).norm).trans
      ((ha p).norm.tsum_le_tsum (fun n => arrival_bound D hf hg hz n p) hs)
  exact hasSum_integral_of_dominated_convergence (fun n _ => b^n)
    (fun n => (measurable_arrival D hF hG z n).aestronglyMeasurable)
    (fun n => .of_forall (arrival_bound D hf hg hz n)) (.of_forall fun _ => hs)
    (integrable_const _) (.of_forall fun p => (ha p).hasSum)

end
end Flows.Framework.YoungStructure.Obstruction

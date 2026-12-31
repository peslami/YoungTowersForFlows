module

public import Flows.Framework.Eigenfunctions.EigenBackward
public import Flows.Framework.Cancellation.EntryVariation

/-! # Variation of the corrected coefficient under inverse returns -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Topology
open scoped NNReal
variable {b : ℝ} {W g : X → ℂ} {K : ℝ≥0}

/-- Change of phase. The local estimate for the
exponential suffices since the phase always has modulus one. -/
theorem eigen_phase_change (b s t : ℝ) :
    ‖Complex.exp (↑(-b*s)*Complex.I) - Complex.exp (↑(-b*t)*Complex.I)‖ ≤
      2 * (|b| * |s-t|) := by
  by_cases h : |b| * |s-t| ≤ 1
  · let u := (↑(-b*(s-t)) : ℂ)*Complex.I
    have hu : ‖u‖ = |b| * |s-t| := by
      unfold u
      rw [norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,abs_mul,abs_neg]
    have he : (↑(-b*s) : ℂ)*Complex.I = u + ↑(-b*t)*Complex.I := by
      unfold u
      push_cast
      ring
    rw [he,Complex.exp_add,← sub_one_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,← hu]
    exact Complex.norm_exp_sub_one_le (hu.trans_le h)
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I,Complex.norm_exp_ofReal_mul_I]
  linarith

/-- Uniform variation after inverse returns.
For a bounded Lipschitz function the change of future affects
both the value and the shift at the earlier return. -/
theorem corrected_variation (b : ℝ) (hl : LipschitzWith K g) (hb : ∀ x, ‖g x‖ ≤ K)
    (n : ℕ) (x z : X) (y : ℕ → ι) :
    ‖V.correctedEigen b g ((backward T.B)^[n] (x,y)) -
      V.correctedEigen b g ((backward T.B)^[n] (z,y))‖ ≤
      K * T.lam ^ n + 2 * (|b| * (T.C * (T.lam ^ n) ^ T.ζ)) * K := by
  obtain ⟨he,hd⟩ := backward_pair (T := T) n x z y
  let p := (backward T.B)^[n] (x,y)
  let q := (backward T.B)^[n] (z,y)
  have h : dist p.1 q.1 ≤ T.lam ^ n := hd.trans
    (mul_le_of_le_one_right (pow_nonneg T.distortion.factor.le _) (T.distortion.diameter x z))
  let s := T.B.shift p.1 (V.π q.2)
  let t := T.B.shift q.1 (V.π q.2)
  have hs : |s-t| ≤ T.C * (T.lam ^ n) ^ T.ζ := (T.regular _ _ _).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg h T.distortion.exponent.le)
      (zero_le_one.trans T.constant))
  let a := Complex.exp (↑(-b*s)*Complex.I)
  let d := Complex.exp (↑(-b*t)*Complex.I)
  simp only [correctedEigen,he]
  change ‖a * g p.1 - d * g q.1‖ ≤ _
  rw [show a * g p.1 - d * g q.1 = a * (g p.1 - g q.1) + (a-d) * g q.1 by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,show ‖a‖ = 1 from Complex.norm_exp_ofReal_mul_I _,one_mul,
    ← dist_eq_norm]
  refine add_le_add ((hl.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left h K.coe_nonneg))
    (mul_le_mul ((eigen_phase_change b s t).trans ?_) (hb _) (norm_nonneg _) ?_)
  · gcongr
  · exact (norm_nonneg (a-d)).trans ((eigen_phase_change b s t).trans (by gcongr))

/-- Choice of inverse depth. The depth is uniform
in the past and in both futures. -/
theorem corrected_depth (b : ℝ) (hl : LipschitzWith K g) (hb : ∀ x, ‖g x‖ ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ x z : X, ∀ y : ℕ → ι,
      ‖V.correctedEigen b g ((backward T.B)^[n] (x,y)) -
        V.correctedEigen b g ((backward T.B)^[n] (z,y))‖ ≤ ε := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one T.distortion.factor.le T.distortion.strict
  have hz := h.rpow_const (Or.inr T.distortion.exponent.le)
  have hd := (h.const_mul (K : ℝ)).add
    ((((hz.const_mul T.C).const_mul |b|).const_mul 2).mul_const (K : ℝ))
  rw [Real.zero_rpow T.distortion.exponent.ne'] at hd
  simp only [mul_zero,zero_mul,add_zero] at hd
  obtain ⟨n,hn⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  exact ⟨n,fun x z y => (V.corrected_variation b hl hb n x z y).trans hn.le⟩

end
end Flows.Framework.YoungStructure.Realization

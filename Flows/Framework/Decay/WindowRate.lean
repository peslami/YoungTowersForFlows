module

public import Flows.Framework.Decay.WindowContraction

/-! # Choice of scale and decay rate -/

@[expose] public section
open Set Filter
namespace Flows.Framework.WindowIteration
noncomputable section
variable {Z : Type*} {f : ℕ → ℝ → Z → ℝ}
    {C a b Q D c ξ T t q d H B : ℝ}
variable {L S : ℝ}

/-- For Remark 9.3. Scale before delay.
The geometric sum fixes a lower scale independently of the
replacement delay. Reserve a factor of two for the delay. -/
theorem choose_scale (hp : 0 < C) (ha : 0 < a) :
    ∃ Q₀ : ℝ, 0 ≤ Q₀ ∧ ∀ Q ≥ Q₀, ∀ D c : ℝ, c*D ≤ Real.log 2 →
      C * Real.exp (c*D-a/2*Q) * (∑' p, kernel a p) ≤ 1/2 := by
  let A := ∑' p, kernel a p
  have hn : 0 ≤ A := tsum_nonneg fun p => by unfold kernel; positivity
  refine ⟨4*C*A/(a/2),by positivity,fun Q hq D c hd => ?_⟩
  have he : Real.exp (c*D) ≤ 2 := (Real.exp_le_exp.mpr hd).trans_eq (Real.exp_log (by norm_num))
  have hq' := (div_le_iff₀ (by positivity : 0 < a/2)).mp hq
  rw [Real.exp_sub]
  change C * (_ / _) * A ≤ _
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hp.le) hn,
    Real.add_one_le_exp (a/2*Q)]

/-- Rate after delay.
Once the replacement delay is fixed, decrease the positive rate
to satisfy all four upper bounds simultaneously. -/
theorem choose_rate (hp : 0 < C) (ha : 0 < a) (hb : 0 < b) (hx : 0 < ξ)
    (hi : ξ * Real.log 2 ≤ a/2) (hq : 0 ≤ Q) (hd : 0 ≤ D)
    (hs : ∀ c : ℝ, c*D ≤ Real.log 2 →
      C * Real.exp (c*D-a/2*Q) * (∑' p, kernel a p) ≤ 1/2) (S : ℝ) :
    ∃ L c : ℝ, Parameters C a b Q S D L c ξ := by
  let L := 2*C/b
  have hl : 0 < L := by unfold L; positivity
  let c := min (min (a/2/C) (ξ/L)) (min (b/2) (Real.log 2/(D+1)))
  have hc : 0 < c := by unfold c; positivity
  have h₁ : c ≤ a/2/C := le_trans (min_le_left _ _) (min_le_left _ _)
  have h₂ : c ≤ ξ/L := le_trans (min_le_left _ _) (min_le_right _ _)
  have h₃ : c ≤ b/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h₄ : c ≤ Real.log 2/(D+1) := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨L,c,hp,ha,hb,hq,hl,?_,hc,hx,hi,(le_div_iff₀ hp).mp h₁,
    (le_div_iff₀ hl).mp h₂,h₃,hs c ?_⟩
  · exact (mul_div_cancel₀ _ hb.ne').symm.le
  linarith [(le_div_iff₀ (by positivity : 0 < D+1)).mp h₄]

/-- Removal of the truncation.
Take the truncation time equal to the time of observation. -/
theorem Parameters.decay (h : Parameters C a b Q S D L c ξ)
    (hb : 0 < B) (hf : ∀ j t z, |f j t z| ≤ B) (hs : Recurrence f C a b Q S D) :
    ∃ A : ℝ, 0 < A ∧ ∀ j t z, |f j t z| ≤ A*2^(ξ*j)*Real.exp (-c*t) := by
  have hp := h.coefficient
  let A := 2*(B*Real.exp (c*(D+L*S)) + C*Real.exp (c*D))
  refine ⟨A,by unfold A; positivity,fun j t z => ?_⟩
  have he := (h.truncated hb hf hs t).2 j t z
  rw [weight,min_self,mul_comm] at he
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc,← Real.exp_add,
    show Real.log 2 * (ξ*j) + -c*t = -(c*t-ξ*Real.log 2*j) by ring,
    Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact he

end
end Flows.Framework.WindowIteration

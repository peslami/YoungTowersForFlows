module

public import Flows.Anosov.Sections.SectionIterateChain

/-! # Comparison at the two ends of a chain -/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Records
variable {W w u : ℕ → ℝ} {m H C K ε : ℝ}

/-- Both directions of the weight comparison. -/
theorem compare_ends {V v : ℝ} (hv : 1 ≤ v)
    (h : V / v ∈ Icc (exp (-C*ε)) (exp (C*ε))) :
    0 < V ∧ v ≤ exp (C*ε) * V ∧ V ≤ exp (C*ε) * v := by
  have hv' := zero_lt_one.trans_le hv
  have h₁ := (le_div_iff₀ hv').mp h.1
  refine ⟨(mul_pos (exp_pos _) hv').trans_le h₁,?_,(div_le_iff₀ hv').mp h.2⟩
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at h₁
  exact h₁

/-- The first return and the exponential moment.
The terminal reference weight is at least one. -/
theorem first_return_weight {V W w a t : ℝ} (he : 0 < ε)
    (hK : 2*C + H ≤ K) (hw : 0 ≤ w)
    (h₁ : 1 ≤ exp (C*ε) * V) (h₂ : W ≤ exp (C*ε) * w)
    (h₃ : V ≤ exp (ε * (H - a*t)) * W) :
    exp (a * ε * t) ≤ exp (K * ε) * w := by
  calc
    _ ≤ exp (a * ε * t) * (exp (C*ε) * V) := le_mul_of_one_le_right (exp_pos _).le h₁
    _ ≤ exp (a * ε * t) * (exp (C*ε) * (exp (ε * (H - a*t)) * (exp (C*ε) * w))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (h₃.trans (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le)) (exp_pos _).le) (exp_pos _).le
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc,← mul_assoc,← exp_add,← exp_add,← exp_add]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hw
      linarith only [mul_le_mul_of_nonneg_right hK he.le]

/-- Reference bounds over an arbitrary number of visits.
The first term incurs the comparison cost only at the two ends. -/
theorem endpoint_bounds (he : 0 < ε) (he' : ε ≤ 1)
    (hC : 0 < C) (hH : 0 < H) (hm : 0 < m)
    (hK : 2*C + H ≤ K) (hK' : H * exp (H + 2*C) ≤ K)
    (hw : ∀ i, 1 ≤ w i) (hu : ∀ i, 0 ≤ u i)
    (hc : ∀ i, W i / w i ∈ Icc (exp (-C*ε)) (exp (C*ε)))
    (hs : ∀ i, W (i+1) ≤ exp (H * ε) * W i ∧
      W (i+1) ≤ exp (-(m * ε)) * W i + (H * exp (H+C) * ε) * u i)
    (n : ℕ) (hn : 1 ≤ n) :
    w n ≤ exp (K * ε * n) * w 0 ∧
      w n ≤ exp (ε * (K - m*n)) * w 0 + K * ε * ∑ i ∈ Finset.range n, u i := by
  have h₀ := (compare_ends (hw 0) (hc 0)).2.2
  have h₁ := (compare_ends (hw n) (hc n)).2.1
  obtain ⟨hs₁,hs₂⟩ := iterate_chain he.le hm.le (by positivity) hu hs n
  have hw₀ := zero_le_one.trans (hw 0)
  constructor
  · refine h₁.trans ((mul_le_mul_of_nonneg_left
      (hs₁.trans (mul_le_mul_of_nonneg_left h₀ (exp_pos _).le)) (exp_pos _).le).trans ?_)
    rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hw₀
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_right hK (show 0 ≤ ε * n by positivity),
      mul_le_mul_of_nonneg_left hn' (mul_pos hC he).le]
  refine h₁.trans ((mul_le_mul_of_nonneg_left hs₂ (exp_pos _).le).trans ?_)
  rw [mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₀ (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hw₀
    linarith only [mul_le_mul_of_nonneg_right (show 2*C ≤ K by linarith) he.le]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => hu i)
  calc
    _ = H * exp (H+C+C*ε) * ε := by rw [exp_add (H+C) (C*ε)]; ring
    _ ≤ H * exp (H + 2*C) * ε := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hH.le) he.le
      linarith only [mul_le_of_le_one_right hC.le he']
    _ ≤ K * ε := mul_le_mul_of_nonneg_right hK' he.le

end Flows.Anosov.Records

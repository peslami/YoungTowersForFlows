module

public import Flows.Framework.Profiles.FewReturns

/-! # Choosing a return threshold linear in elapsed time -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)
open scoped ENNReal
noncomputable section

include V in
/-- Linear threshold. Choose a positive slope
small enough to retain half the exponential decay in time.
The same rate controls contraction above the threshold. -/
theorem count_rate (ht : T.ExponentialTail) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ t : ℝ, 0 ≤ t → ∃ n : ℕ,
      T.ν {x | T.partialMap.count x t < n} ≤ ENNReal.ofReal (D * Real.exp (-c*t)) ∧
      ∀ k : ℕ, n ≤ k → T.lam ^ k ≤ Real.exp (-c*t) := by
  obtain ⟨a,C,ha,hC,h⟩ := V.few_returns ht
  let δ := 1 / (2*(C+1))
  have hd : 0 < δ := by unfold δ; positivity
  have he : C * δ ≤ 1/2 := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have hl := Real.log_neg T.distortion.factor T.distortion.strict
  let c := min (a/2) (-Real.log T.lam * δ)
  refine ⟨c, Real.exp (C*a),lt_min (by positivity) (mul_pos (neg_pos.mpr hl) hd),Real.exp_pos _,
    fun t ht => ⟨⌈δ*t⌉₊,?_,?_⟩⟩
  · refine (h t ht _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.exp_add,Real.exp_le_exp]
    have hn := Nat.ceil_lt_add_one (mul_nonneg hd.le ht)
    have h₁ := mul_le_mul_of_nonneg_left hn.le (mul_nonneg hC ha.le)
    have h₂ := mul_le_mul_of_nonneg_right he (mul_nonneg ha.le ht)
    have h₃ := mul_le_mul_of_nonneg_right (show c ≤ a/2 from min_le_left _ _) ht
    linarith
  · intro k hk
    have hk' : δ*t ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    have h₁ := mul_le_mul_of_nonpos_right hk' hl.le
    have h₂ := mul_le_mul_of_nonneg_right
      (show c ≤ -Real.log T.lam * δ from min_le_right _ _) ht
    have hx : (k : ℝ) * Real.log T.lam ≤ -c*t := by linarith
    simpa only [Real.exp_nat_mul,Real.exp_log T.distortion.factor] using Real.exp_le_exp.mpr hx

end
end Realization
end YoungStructure
end Flows.Framework

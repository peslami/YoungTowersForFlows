module

public import Flows.Anosov.RelativeMotion.PassageSmallShift

/-! # Jacobians under a bounded shift -/

@[expose] public section
open Real
noncomputable section
namespace Flows.Anosov.Passage.Reference
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} (h : Reference A V)

/-- Bounded durations.
Double the allowed duration using the cocycle identity. -/
theorem bounded_jac (R : ℝ) :
    ∃ K > 0, ∀ t : ℝ, |t| ≤ R → ∀ p : M, h.jac t p ≤ K := by
  obtain ⟨δ,C,hδ,hC,hc⟩ := h.short_jac
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (R/δ) (show (1:ℝ) < 2 by norm_num)
  have aux (k : ℕ) :
      ∃ K > 0, ∀ t : ℝ, |t| ≤ 2^k*δ → ∀ p : M, h.jac t p ≤ K := by
    induction k with
    | zero => exact ⟨C,hC,by simpa using hc⟩
    | succ k ih =>
      obtain ⟨K,hK,hb⟩ := ih
      refine ⟨K*K,mul_pos hK hK,?_⟩
      intro t ht p
      have ht' : |t/2| ≤ 2^k*δ := by
        rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
        rw [pow_succ] at ht
        linarith
      rw [← add_halves t,h.jac_add]
      exact mul_le_mul (hb _ ht' _) (hb _ ht' _) (h.jac_pos _ _).le hK.le
  obtain ⟨K,hK,hb⟩ := aux n
  exact ⟨K,hK,fun t ht => hb t (ht.trans ((div_lt_iff₀ hδ).mp hn).le)⟩

/-- Translation of the initial point.
Compare the Jacobians at every elapsed time with one multiplicative factor. -/
theorem shift_jac (R : ℝ) :
    ∃ K > 0, ∀ t : ℝ, |t| ≤ R → ∀ T : ℝ, ∀ p : M,
      h.jac T p ≤ K * h.jac T (A.act t p) := by
  obtain ⟨K,hK,hb⟩ := h.bounded_jac R
  refine ⟨K*K,mul_pos hK hK,?_⟩
  intro t ht T p
  calc h.jac T p = h.jac (-t+(T+t)) p := by rw [show -t+(T+t) = T by ring]
       _ = h.jac (-t) (A.act (T+t) p) * (h.jac T (A.act t p) * h.jac t p) := by
         rw [h.jac_add,h.jac_add T t]
       _ ≤ K * (h.jac T (A.act t p) * K) :=
         mul_le_mul (hb _ (by rwa [abs_neg]) _)
           (mul_le_mul_of_nonneg_left (hb t ht _) (h.jac_pos _ _).le)
           (mul_pos (h.jac_pos _ _) (h.jac_pos _ _)).le hK.le
       _ = _ := by ring

end Flows.Anosov.Passage.Reference

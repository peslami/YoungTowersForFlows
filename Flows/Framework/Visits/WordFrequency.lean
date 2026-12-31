module

public import Flows.Framework.Visits.VisitDiscount

/-! # Every set containing an inverse word is visited exponentially often

A fixed block contracts the integral of the visit penalty. A positive
fraction of visits then follows outside a set of exponentially small
measure. This argument also covers the empty word.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Visits
variable {X : Type*} {F : X → X} {Z : Set X} {w : X → ℝ} {C c ε : ℝ}
variable [MeasurableSpace X] {ν : Measure X} {k : ℕ} {δ : ℝ}

/-- Decay at every length. Pay for a final block of
length less than the fixed return length by one constant factor. -/
theorem VisitLower.decay (h : VisitLower F Z ν k δ)
    (hf : MeasurePreserving F ν ν) (hz : MeasurableSet Z) (hν : ν univ = 1)
    (hk : 0 < k) (hd : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (b*n)) * (∫⁻ x, discount F Z n x ∂ν) ≤
        ENNReal.ofReal (1+δ/2) := by
  let b := Real.log (1+δ/2) / k
  have hl : 1 < 1+δ/2 := by linarith
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hb : 0 < b := div_pos (Real.log_pos hl) hk'
  have he : Real.exp (b*k) = 1+δ/2 := by
    rw [show b*k = Real.log (1+δ/2) from div_mul_cancel₀ _ hk'.ne', Real.exp_log (by positivity)]
  refine ⟨b,hb,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n k with hn | hn
    · have hu : (∫⁻ x, discount F Z n x ∂ν) ≤ 1 := by
        refine (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) ?_).trans_eq ?_
        · intro x
          exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (total_nonneg F Z (fun _ => zero_le_one) n x)))
        · rw [lintegral_const,one_mul,hν]
      refine (mul_le_of_le_one_right bot_le hu).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← he]
      exact Real.exp_monotone (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn.le) hb.le)
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
      have hw := h.recurrence hf hz hk hd j
      rw [Nat.cast_add,mul_add,add_comm (b*k),Real.exp_add,he,
        ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc]
      exact (mul_le_mul_right hw _).trans (ih j (Nat.lt_add_of_pos_left hk))

/-- Deficit measure. On the deficit set the inverse
of the penalty is at most the exponential of half the decay rate
times the length. -/
theorem VisitLower.often (h : VisitLower F Z ν k δ)
    (hf : MeasurePreserving F ν ν) (hz : MeasurableSet Z) (hν : ν univ = 1)
    (hk : 0 < k) (hd : 0 < δ) : Often F Z ν := by
  obtain ⟨b,hb,hu⟩ := h.decay hf hz hν hk hd
  refine ⟨b/2,b/2,1+δ/2,by positivity,by positivity,by positivity,fun n _ => ?_⟩
  let S := {x | count F Z n x < b/2*n}
  have hs : MeasurableSet S := measurableSet_lt (measurable_count hf.measurable hz n) measurable_const
  have hi (x : X) : S.indicator (fun _ => (1 : ℝ≥0∞)) x ≤
      ENNReal.ofReal (Real.exp (-(b/2)*n)) *
        (ENNReal.ofReal (Real.exp (b*n)) * discount F Z n x) := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,discount,← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,← Real.exp_add]
      change count F Z n x < b/2*n at hx
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (by linarith))
    · rw [indicator_of_notMem hx]
      exact bot_le
  have hw := lintegral_mono (μ := ν) hi
  rw [lintegral_indicator hs,setLIntegral_one,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hw
  refine hw.trans ((mul_le_mul_right (hu n) _).trans_eq ?_)
  rw [mul_comm,ENNReal.ofReal_mul (show 0 ≤ 1+δ/2 by positivity)]

/-- Lemma 3.2 (Inverse word assertion). A full inverse word in the
visiting set supplies the required lower bound by the Gibbs identities. -/
theorem often_of_word {ι Y M : Type*} [MeasurableSpace ι] [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
    (T : YoungStructure ψ X Y ι) (hz : MeasurableSet Z) (u : List ι)
    (hu : ∀ x, T.B.back u x ∈ Z) : Often T.F Z T.ν := by
  let _ := T.alphabet
  obtain ⟨z,_⟩ := nonempty_of_measure_ne_zero (T.mass.trans_ne one_ne_zero)
  obtain ⟨k,hk,δ,hd,h⟩ := visit_lower T.strips T.distortion z hz u hu
  exact h.often T.strips.invariant hz T.mass hk hd

end Flows.Framework.Visits

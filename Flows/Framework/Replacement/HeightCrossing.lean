module

public import ErgodicTheory.Suspension.Suspension

/-! # Crossing a level between two consecutive origins -/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework.Tower.Suspension
variable {P : Type*} [MeasurableSpace P] (D : Suspension P)
noncomputable section

/-- Unique crossing. A uniform positive drop
makes the set of indices with nonnegative height nonempty and
bounded above. Equality at zero belongs to the departing interval. -/
theorem crossing {f : ℤ → ℝ} {c : ℝ} (hc : 0 < c) (h : ∀ i, f (i+1) + c ≤ f i) :
    ∃! i : ℤ, 0 ≤ f i ∧ f (i+1) < 0 := by
  have hm : Antitone (fun i : ℤ => f i + i*c) := by
    apply antitone_int_of_succ_le
    intro i
    push_cast
    linarith [h i]
  let b := ⌊f 0 / c⌋
  have hb : ∃ k : ℤ, ∀ i : ℤ, 0 ≤ f i → i ≤ k := by
    refine ⟨max 0 b,fun i hi => ?_⟩
    rcases le_total i 0 with e | e
    · exact le_max_of_le_left e
    refine le_max_of_le_right (Int.le_floor.mpr ((le_div_iff₀ hc).mpr ?_))
    have ht := hm e
    simp only [Int.cast_zero,zero_mul,add_zero] at ht
    linarith
  have he : ∃ i : ℤ, 0 ≤ f i := by
    refine ⟨min 0 b,?_⟩
    have ht := hm (min_le_left (0 : ℤ) b)
    simp only [Int.cast_zero,zero_mul,add_zero] at ht
    have hl := (le_div_iff₀ hc).mp (Int.le_floor.mp (min_le_right (0 : ℤ) ⌊f 0 / c⌋))
    unfold b at *
    linarith
  obtain ⟨i,hi,hu⟩ := Int.exists_greatest_of_bdd hb he
  refine ⟨i,⟨hi,lt_of_not_ge fun e => ?_⟩,fun j hj => ?_⟩
  · have := hu (i+1) e
    omega
  have hd : StrictAnti f := strictAnti_int_of_succ_lt fun k => by linarith [h k]
  refine le_antisymm (hu _ hj.1) (le_of_not_gt fun e => ?_)
  exact (not_lt_of_ge (hi.trans (hd.antitone (show j+1 ≤ i by omega)))) hj.2

end
end Flows.Framework.Tower.Suspension

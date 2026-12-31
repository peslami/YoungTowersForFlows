module

public import Flows.Framework.Recovery.HeightSize
public import Flows.Framework.Profiles.PastSums

/-! # Height tails after a sequence of unstable returns -/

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

/-- Nonnegative preceding time.
Every unstable return time is bounded below by the same
positive constant, including on the exceptional pasts. -/
theorem elapsed_previous_nonneg (n : ℕ) (y : ℕ → ι) :
    0 ≤ elapsed tail V.previousTime n y := by
  induction n generalizing y with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (T.positive.le.trans (T.lowerU _ _)) (ih _)

/-- Integrated translated tail.
Choose a moment exponent no larger than the height exponent.
The displacement factor in the tail estimate then integrates
directly against the normalized past measure. -/
theorem recovery_tail (ht : T.ExponentialTail) {a : ℝ} (ha : 0 < a) :
    ∃ c C D : ℝ, 0 < c ∧ c ≤ a ∧ 0 ≤ C ∧ 0 < D ∧
      ∀ (n : ℕ) (K b : ℝ) (F : (ℕ → ι) → ℝ → ℝ), 0 ≤ K →
        Measurable (Function.uncurry F) →
        (∀ᵐ y ∂V.E.m.snd, WeightedHeight (F y) a (elapsed tail V.previousTime n y) K) →
        Integrable (fun y => heightTail b (F y)) V.E.m.snd ∧
        (∫ y, heightTail b (F y) ∂V.E.m.snd) ≤ K*D*Real.exp (C*n-c*b) := by
  obtain ⟨r,C,D,hr,hC,hD,hm⟩ := V.unstable_moments ht
  let c := min a r
  have hc : 0 < c := lt_min ha hr
  refine ⟨c,C*c,D,hc,min_le_left _ _,by positivity,hD,fun n K b F hk hf hw => ?_⟩
  let E (y : ℕ → ι) := Real.exp (c * elapsed tail V.previousTime n y)
  have he : Measurable E := (measurable_const.mul (measurable_elapsed measurable_tail
    V.measurable_previousTime n)).exp
  have hp : ∀ᵐ y ∂V.E.m.snd, 0 ≤ E y := Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hu := hm c hc.le (min_le_right _ _) n
  have hi : Integrable E V.E.m.snd := by
    refine ⟨he.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal hp]
    exact hu.trans_lt ENNReal.ofReal_lt_top
  have hE : (∫ y, E y ∂V.E.m.snd) ≤ D*Real.exp (C*c*n) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_integral_eq_lintegral_ofReal hi hp]
    exact hu
  let L := K*Real.exp (-(c*b))
  have hl : 0 ≤ L := by unfold L; positivity
  have hb : ∀ᵐ y ∂V.E.m.snd, ‖heightTail b (F y)‖ ≤ L * E y := by
    filter_upwards [hw] with y hy
    rw [Real.norm_of_nonneg (show 0 ≤ heightTail b (F y) from Real.sqrt_nonneg _)]
    have hmy : Measurable (F y) := hf.comp (measurable_const.prodMk measurable_id)
    refine (hy.tail hmy hc.le (min_le_left _ _) (V.elapsed_previous_nonneg n y) b).size.trans_eq ?_
    unfold L E
    rw [mul_assoc,← Real.exp_add,mul_comm _ K]
    ring_nf
  have hj := (hi.const_mul L).mono' (measurable_heightTail hf b).aestronglyMeasurable hb
  refine ⟨hj,le_trans (integral_mono_ae hj (hi.const_mul L)
    (hb.mono fun y hy => (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hy))) ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hE hl).trans_eq ?_
  unfold L
  rw [sub_eq_add_neg,Real.exp_add]
  ring

end
end Flows.Framework.YoungStructure.Realization

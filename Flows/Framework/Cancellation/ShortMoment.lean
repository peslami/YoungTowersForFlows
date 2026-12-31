module

public import Flows.Framework.Cancellation.PastSectionBound

/-! # The preceding time in the observation error -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open scoped ENNReal
noncomputable section
variable {a c L D K : ℝ}

/-- First moment on the past marginal.
Choose twice the weight exponent in the common range of the
window estimate and the stable roof moment. The past marginal
has mass one, so its square estimate bounds the first moment. -/
theorem short_moment (ht : T.ExponentialTail) (hc : 0 < c) :
    ∃ a L J : ℝ, 0 < a ∧ 2*a ≤ c ∧ 0 ≤ L ∧ 0 < J ∧
      ∀ (n : ℕ) (x : X) (B : ℝ), 0 ≤ B →
        let f := fun y => Real.exp (a * preceding (T := T) n (x,y)) * B
        Integrable f V.E.m.snd ∧
          (∫ y, |f y| ∂V.E.m.snd) ≤ J * (Real.exp (L*a*n)*B) := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨V.E.mass.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨d,L,hd,hL,hm⟩ := V.stable_moments ht
  obtain ⟨J,hJ,hs⟩ := V.preceding_past_square
  let a := min c d / 2
  have ha : 0 < a := half_pos (lt_min hc hd)
  have he : 2*a = min c d := by unfold a; ring
  refine ⟨a,L,J,ha,he.trans_le (min_le_left _ _),hL,hJ,?_⟩
  intro n x B hB f
  obtain ⟨hf,hi,hu⟩ := hs (hm (2*a) (by positivity) (he.trans_le (min_le_right _ _)) n x) B
  refine ⟨((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi).integrable
    (by norm_num),?_⟩
  have hp (y) : 0 ≤ f y := mul_nonneg (Real.exp_pos _).le hB
  simp only [abs_of_nonneg (hp _)]
  exact le_of_sq_le_sq ((height_mean_square V.E.mass f hi).trans hu) (by positivity)

/-- Cost of logarithmically many returns.
The same constant absorbs the initial factor and the time
growth while retaining the decay exponent at every signed time. -/
theorem short_moment_cost (ha : 0 < a) (hL : 0 ≤ L) (hD : 0 ≤ D) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 ≤ q → ∀ n : ℕ, (n:ℝ) ≤ D*q → ∀ t : ℝ,
      K * (Real.exp (L*a*n) * Real.exp (-a*t)) ≤ C * Real.exp (C*q-a*t) := by
  let C := max K (L*a*D+1)
  have h : L*a*D+1 ≤ C := le_max_right _ _
  have hc : 0 < C := lt_of_lt_of_le (by positivity) h
  refine ⟨C,hc,fun q hq n hn t => ?_⟩
  rw [← Real.exp_add]
  refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (hK.trans (le_max_left _ _))
  linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ L*a by positivity),
    mul_le_mul_of_nonneg_right h hq,hq]

end
end Flows.Framework.YoungStructure.Realization

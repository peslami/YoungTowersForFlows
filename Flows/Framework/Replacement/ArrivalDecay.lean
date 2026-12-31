module

public import Flows.Framework.Replacement.PastDecay
public import Flows.Framework.Recovery.WeightedIntegral

/-! # Uniform estimates for delayed profiles -/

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
open NaturalExtension
variable {v : X → ℝ → ℝ} {g : M → ℝ} {L : ℝ}
variable {B γ D : ℝ}
variable {χ : ℝ → ℝ} {K : ℝ}
variable {A c R : ℝ} {U W : X × (ℕ → ι) → ℝ → ℝ}

open Real

/-- Uniform decay of the delayed profile.
The same constants work for every delay and every admissible exponent. -/
theorem delayedProfile_decay (ht : T.ExponentialTail) (hk : Smoothing χ K) (L : ℝ) :
    ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∀ (v : X → ℝ → ℝ) (γ B : ℝ),
      Measurable (uncurry v) → (∀ x t, v x t ≠ 0 → |t| ≤ L) → PointwiseRegular v γ B →
      0 ≤ B → 0 < γ → γ ≤ T.ζ → ∀ D : ℝ, ProfileDecay (V.delayedProfile χ v D) γ (A*B) c := by
  obtain ⟨c,hc,he⟩ := ht
  obtain ⟨R,hR⟩ := T.bounded
  obtain ⟨a,ha,ha'⟩ := V.density_slices
  obtain ⟨b,hb,hb'⟩ := V.arrival_slices hk L
  let J := exp (c*(R+1+1)) * ∫ y, exp (c * V.previousTime y) ∂V.E.m.snd
  have hJ : 0 ≤ J := mul_nonneg (exp_pos _).le (integral_nonneg fun _ => (exp_pos _).le)
  refine ⟨2*a*b*J,c,by positivity,hc,?_⟩
  intro v γ B hm hs hv hB hg hz D
  let U := fun p : X × (ℕ → ι) => fun s => V.E.H p.1 p.2 * V.arrival χ v D p s
  have hu : Measurable (uncurry U) :=
    (V.E.measurable.comp measurable_fst).mul (V.measurable_arrival hk hm D)
  have heq : V.delayedProfile χ v D = fun x s => ∫ y, U (x,y) s ∂V.E.m.snd := by
    funext x s
    exact V.conditional_formula x (fun y => V.arrival χ v D (x,y) s)
  rw [heq,show 2*a*b*J*B = 2*a*(b*B)*J by ring]
  exact V.slice_decay hc (V.previous_integrable hc he) (by positivity) hg hu
    ((ha' γ hg hz).mul (hb' v γ B hs hv hB hg hz D))
    fun p s hp => (V.arrival_support hk hR p s (right_ne_zero_of_mul hp)).1

/-- Absolute integrability before averaging.
The preceding return supplies a majorant integrable in the past.
The remaining exponential is integrable on the whole height axis. -/
theorem integrable_arrival (ht : T.ExponentialTail) (hk : Smoothing χ K)
    (hm : Measurable (uncurry v)) (hs : ∀ x t, v x t ≠ 0 → |t| ≤ L)
    (hv : PointwiseRegular v γ B) (hB : 0 ≤ B) (hg : 0 < γ) (hz : γ ≤ T.ζ) (D : ℝ) :
    Integrable (uncurry (V.arrival χ v D)) (V.E.m.prod volume) := by
  obtain ⟨c,hc,he⟩ := ht
  obtain ⟨R,hR⟩ := T.bounded
  obtain ⟨b,hb,hb'⟩ := V.arrival_slices hk L
  have hi : Integrable (fun s : ℝ => exp (-c*|s|)) := by
    refine (WeightedHeight.inverse_square (half_pos hc)).congr (ae_of_all _ fun s => ?_)
    dsimp only
    rw [← exp_nat_mul]
    push_cast
    ring_nf
  have hp : MeasurePreserving Prod.snd V.E.m V.E.m.snd := ⟨measurable_snd,rfl⟩
  have hj := hp.integrable_comp_of_integrable (V.previous_integrable hc he)
  refine ((hj.const_mul (b*B*exp (c*(R+1)))).mul_prod hi).mono'
    (V.measurable_arrival hk hm D).aestronglyMeasurable (ae_of_all _ ?_)
  rintro ⟨p,s⟩
  simp only [uncurry,comp_apply,Real.norm_eq_abs]
  by_cases h : V.arrival χ v D p s = 0
  · rw [h,abs_zero]; positivity
  have hu := (V.arrival_support hk hR p s h).1
  rw [mul_assoc (b*B),mul_assoc (b*B),← exp_add,← exp_add]
  exact ((hb' v γ B hs hv hB hg hz D).size p s).trans
    (le_mul_of_one_le_right (by positivity) (one_le_exp (by
      linarith [mul_le_mul_of_nonneg_left hu hc.le])))

end
end Flows.Framework.YoungStructure.Realization

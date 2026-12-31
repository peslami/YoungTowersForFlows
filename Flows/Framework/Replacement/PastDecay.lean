module

public import Flows.Framework.Replacement.ArrivalBounds
public import Flows.Framework.Profiles.PastMoment

/-! # Exponential decay after integration over the past -/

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

/-- Exponential profile bounds.
The size and both local variations decay at the first height. -/
structure ProfileDecay (v : X → ℝ → ℝ) (γ B c : ℝ) : Prop where
  measurable : Measurable (uncurry v)
  size : ∀ x s, |v x s| ≤ B * exp (-c*|s|)
  height : ∀ x s t, |s-t| ≤ 1 → |v x s - v x t| ≤ B * exp (-c*|s|) * |s-t|
  spatial : ∀ x z s, |v x s - v z s| ≤ B * exp (-c*|s|) * dist x z ^ γ

/-- Exponential moment on the contributing pasts.
Where the integrand is nonzero the exponential of the preceding
return time compensates for the decay at the given height. -/
theorem past_decay_bound {f : (ℕ → ι) → ℝ} {s : ℝ} (hc : 0 < c)
    (hi : Integrable (fun y => exp (c * V.previousTime y)) V.E.m.snd)
    (hb : 0 ≤ B) (hf : ∀ y, |f y| ≤ B)
    (hs : ∀ y, f y ≠ 0 → |s| ≤ V.previousTime y + R) :
    |∫ y, f y ∂V.E.m.snd| ≤ B * (exp (c*R) * ∫ y, exp (c*V.previousTime y) ∂V.E.m.snd) *
      exp (-c*|s|) := by
  have h (y) : ‖f y‖ ≤ B * exp (c*R) * exp (-c*|s|) * exp (c*V.previousTime y) := by
    by_cases he : f y = 0
    · rw [he,norm_zero]; positivity
    rw [Real.norm_eq_abs,mul_assoc B,mul_assoc B,← exp_add,← exp_add]
    exact (hf y).trans (le_mul_of_one_le_right hb
      (one_le_exp (by linarith [mul_le_mul_of_nonneg_left (hs y he) hc.le])))
  rw [← Real.norm_eq_abs]
  have ht := norm_integral_le_of_norm_le (hi.const_mul (B * exp (c*R) * exp (-c*|s|)))
    (ae_of_all _ h)
  rw [integral_const_mul] at ht
  exact ht.trans_eq (by ring)

/-- Decay of an averaged density.
For the difference of two sections the support enlargement
is at most one additional unit, uniformly in both futures. -/
theorem slice_decay (hc : 0 < c)
    (hi : Integrable (fun y => exp (c * V.previousTime y)) V.E.m.snd)
    (hb : 0 ≤ B) (hg : 0 < γ) (hm : Measurable (uncurry U)) (hu : SliceBounds U γ B)
    (hz : ∀ p s, U p s ≠ 0 → |s| ≤ V.previousTime p.2 + R) :
    ProfileDecay (fun x s => ∫ y, U (x,y) s ∂V.E.m.snd) γ
      (B * (exp (c*(R+1)) * ∫ y, exp (c*V.previousTime y) ∂V.E.m.snd)) c := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨V.E.mass.trans_lt ENNReal.one_lt_top⟩
  have hu' (x : X) (s : ℝ) : Integrable (fun y => U (x,y) s) V.E.m.snd :=
    Integrable.of_bound (hm.comp ((measurable_const.prodMk measurable_id).prodMk
      measurable_const)).aestronglyMeasurable B
        (ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (hu.size _ _))
  have hd (x z : X) (s t : ℝ) (ht : |s-t| ≤ 1) :
      |(∫ y, U (x,y) s ∂V.E.m.snd) - ∫ y, U (z,y) t ∂V.E.m.snd| ≤
        B * (exp (c*(R+1)) * ∫ y, exp (c*V.previousTime y) ∂V.E.m.snd) *
          exp (-c*|s|) * (|s-t| + dist x z ^ γ) := by
    rw [← integral_sub (hu' x s) (hu' z t)]
    have hh (y) (he : U (x,y) s - U (z,y) t ≠ 0) : |s| ≤ V.previousTime y + (R+1) := by
      by_cases ha : U (x,y) s = 0
      · have hx : U (z,y) t ≠ 0 := by simpa [ha] using he
        have hy : |t| ≤ V.previousTime y + R := hz (z,y) t hx
        linarith [abs_sub_le s t 0,sub_zero s,sub_zero t,show |s| ≤ |s-t| + |t| by
          simpa using abs_sub_le s t 0]
      have hy : |s| ≤ V.previousTime y + R := hz (x,y) s ha
      linarith
    exact (V.past_decay_bound hc hi (by positivity)
      (fun y => hu.change x z y s t ht) hh).trans_eq (by ring)
  refine ⟨?_,?_,?_,?_⟩
  · have h : Measurable (fun q : (X × ℝ) × (ℕ → ι) => U (q.1.1,q.2) q.1.2) :=
      hm.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  · intro x s
    exact V.past_decay_bound hc hi hb (fun y => hu.size (x,y) s) fun y he =>
      (hz (x,y) s he).trans (by dsimp; linarith)
  · intro x s t ht
    simpa [Real.zero_rpow hg.ne'] using hd x x s t ht
  intro x z s
  simpa using hd x z s s (by simp)

end
end Flows.Framework.YoungStructure.Realization

module

public import Flows.Framework.Profiles.StablePairing

/-! # The two contributions to the stable entry error -/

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
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}

/-- Error from changing the past.
Keep the height profile fixed and subtract the observation
averaged with the joint measure from the single plaque observation. -/
def pastError (u : Profile X Y) (t : ℝ) (g : M → ℝ) :=
  u.observe ψ T.b T.ν t g - V.stableObservation u.value t g

/-- Integral of the difference.
Both tests use the same future, height and signed observation time. -/
theorem past_error_eq (u : Profile X Y) (t : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ L) :
    V.pastError u t g = ∫ z : (X × (ℕ → ι)) × ℝ, u.value z.1.1 z.2 *
      (g (ψ.act (t+z.2) (T.b (z.1.1,u.past))) -
       g (ψ.act (t+z.2) (T.b (z.1.1,V.π z.1.2)))) ∂V.E.m.prod volume := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have hi := V.stable_pair_integrable (profile_integrable T.mass u)
    (V.measurable.comp measurable_snd) t hg hb
  have hj := V.stable_pair_integrable (profile_integrable T.mass u)
    (measurable_const (a := u.past)) t hg hb
  have he : V.stableObservation u.value t g = ∫ z, stablePair T u.value
      (V.π ∘ Prod.snd) t g z ∂V.E.m.prod volume := (integral_prod _ hi).symm
  rw [pastError,← V.fixed_pair u t hg hb,he,← integral_sub hj hi]
  simp only [stablePair,comp_apply,mul_sub]

/-- Observation of the centered entry.
Move the reference term outside both integrals at index zero. -/
theorem entry_observation (u w : Profile X Y) (Q : ℝ) (j : ℕ)
    (t : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ L) :
    V.stableObservation (T.entry u w Q j) t g =
      V.stableObservation (T.atStable (u.output Q j)).value t g -
        if j = 0 then u.mass T.ν * V.stableObservation (T.atStable (w.output Q 0)).value t g
        else 0 := by
  by_cases hj : j = 0
  · subst j
    let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
    have hi (v : Profile X Y) := V.stable_pair_integrable (profile_integrable T.mass v)
      (V.measurable.comp measurable_snd) t hg hb
    have he := V.stable_pair_integrable (T.entry_integrable u w Q 0)
      (V.measurable.comp measurable_snd) t hg hb
    have ht := integral_sub (hi (T.atStable (u.output Q 0)))
      ((hi (T.atStable (w.output Q 0))).const_mul (u.mass T.ν))
    rw [integral_const_mul,integral_prod _ (hi _),integral_prod _ (hi _)] at ht
    rw [ite_eq_left rfl]
    refine Eq.trans (integral_prod _ he).symm (Eq.trans ?_ ht)
    simp only [stablePair,entry,ite_true,sub_mul,mul_assoc]
  have he : T.entry u w Q j = (T.atStable (u.output Q j)).value := by
    funext x s
    simp [entry,hj]
  rw [he,ite_eq_right hj,sub_zero]

/-- Separation of the two errors.
Only the zero index incurs a second change of past. -/
theorem entry_error (u w : Profile X Y) (Q : ℝ) (j : ℕ)
    (t : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ L) :
    u.centered w ψ T.u T.ν Q j t g - V.stableObservation (T.entry u w Q j) t g =
      V.pastError (T.atStable (u.output Q j)) t g -
        if j = 0 then u.mass T.ν * V.pastError (T.atStable (w.output Q 0)) t g else 0 := by
  rw [V.entry_observation u w Q j t hg hb]
  simp only [Profile.centered,pastError,observe_atStable]
  split <;> ring

end
end Flows.Framework.YoungStructure.Realization

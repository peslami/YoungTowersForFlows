module

public import Flows.Framework.Landing.Observations

/-! # Delayed families of profiles -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}
variable {o : X × Y → M} {ν : Measure X} {g : M → ℝ}
    {B : Type*} [MeasurableSpace B] {m : Measure B}

/-- Measurable family. The delay, the past
and the profile depend on the label. The last measurability
condition is joint in label, future and height. -/
structure ProfileFamily (B X Y : Type*) [MeasurableSpace B] [MeasurableSpace X]
    [MeasurableSpace Y] where
  delay : B → ℝ
  profile : B → Profile X Y
  nonneg : ∀ b, 0 ≤ delay b
  clock : Measurable delay
  plaque : Measurable fun b => (profile b).past
  values : Measurable fun p : (B × X) × ℝ => (profile p.1.1).value p.1.2 p.2

namespace ProfileFamily
variable (U : ProfileFamily B X Y)

/-- Delayed observation. Evaluate each
profile at elapsed time minus its own delay. -/
noncomputable def delayed (ψ : BorelFlow M) (o : X × Y → M) (ν : Measure X)
    (t : ℝ) (g : M → ℝ) (b : B) :=
  (U.profile b).observe ψ o ν (t-U.delay b) g

/-- Measurability in the label. Both integrals
retain measurability in the remaining variables. -/
theorem measurable_delayed (ψ : BorelFlow M) (ho : Measurable o)
    [IsFiniteMeasure ν] (t : ℝ) (hg : Measurable g) :
    Measurable (U.delayed ψ o ν t g) := by
  have h : Measurable fun p : (B × X) × ℝ =>
      (U.profile p.1.1).contribution ψ o (t-U.delay p.1.1) g p.1.2 p.2 := by
    have h₁ : Measurable fun p : (B × X) × ℝ => p.1.1 :=
      measurable_fst.comp measurable_fst
    exact U.values.mul (hg.comp (ψ.measurable.comp
      (((measurable_const.sub (U.clock.comp h₁)).add measurable_snd).prodMk
        (ho.comp ((measurable_snd.comp measurable_fst).prodMk (U.plaque.comp h₁))))))
  have h' : StronglyMeasurable fun p : B × X =>
      ∫ s, (U.profile p.1).contribution ψ o (t-U.delay p.1) g p.2 s :=
    h.stronglyMeasurable.integral_prod_right'
  exact (h'.integral_prod_right' (ν := ν)).measurable

variable [MetricSpace X]

/-- Integrability over labels. The estimate
allows arbitrary nonnegative delays, including delays larger
than the observation time. -/
theorem integrable_delayed (ψ : BorelFlow M) (ho : Measurable o) (hn : ν univ = 1)
    [IsFiniteMeasure m] (t : ℝ) (hg : Measurable g) (hb : ∀ p, |g p| ≤ L)
    (hu : ∀ b, (U.profile b).Regular K α R) :
    Integrable (U.delayed ψ o ν t g) m ∧
      ∀ b, |U.delayed ψ o ν t g b| ≤ (1+2*R)*K * |L| := by
  let _ : IsFiniteMeasure ν := ⟨by rw [hn]; exact ENNReal.one_lt_top⟩
  have h (b) : |U.delayed ψ o ν t g b| ≤ (1+2*R)*K * |L| :=
    (Profile.observation_bound ψ ho hn _ hg hb (hu b).constant (hu b).radius
      (hu b).support (hu b).height).2
  exact ⟨(integrable_const _).mono' (U.measurable_delayed ψ ho t hg).aestronglyMeasurable
    (Eventually.of_forall fun b => by rw [Real.norm_eq_abs]; exact h b),h⟩

end ProfileFamily
end Flows.Framework

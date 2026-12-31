module

public import Flows.Framework.Mixing.LandingReduction

/-! # Comparison with a reference observation -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι}
    {u : Profile X Y} {g : M → ℝ} {r : (M → ℝ) → ℝ → ℝ}
    {K R α L β C P d c q t s J : ℝ}

omit [MeasurableSpace M] [MetricSpace M] [MetricSpace Y] [MeasurableSpace Y] in
/-- Lower exponent and larger radius.
All distances and translations used in the estimates are at most one. -/
theorem Profile.Regular.weaken {S : ℝ} (hu : u.Regular K α R)
    (hd : ∀ x z : X, dist x z ≤ 1) (hb : 0 < β) (ha : β ≤ α) (hs : R ≤ S) :
    u.Regular K β S := by
  have he {f : ℝ → ℝ} {a : ℝ} (h : HeightBound f (K * a^α)) (h₀ : 0 ≤ a) (h₁ : a ≤ 1) :
      HeightBound f (K * a^β) := by
    have hl := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge_of_imp h₀ h₁ ha
        (fun _ hz => absurd hz hu.exponent.1.ne')) hu.constant.le
    exact ⟨h.1.trans hl,h.2.1,h.2.2.trans (pow_le_pow_left₀ h.1 hl 2)⟩
  exact ⟨hu.constant,⟨hb,ha.trans hu.exponent.2⟩,hu.radius.trans hs,
    fun x a h => hu.support x a (hs.trans h),hu.height,
    fun x v hv => he (hu.translate x v hv) (abs_nonneg _) hv,
    fun x z => he (hu.future x z) dist_nonneg (hd _ _)⟩

/-- Uniform observation and mass bounds.
The height support controls both estimates at arbitrary times. -/
theorem YoungStructure.observation_bounds (T : YoungStructure ψ X Y ι)
    (hu : u.Regular K α R) (hg : HolderControl g 1 L) (t : ℝ) :
    |u.observe ψ T.u T.ν t g| ≤ (1+2*R)*K*L ∧ |u.mass T.ν| ≤ (1+2*R)*K := by
  let _ := T.phase_borel
  constructor
  · simpa only [abs_of_nonneg hg.nonneg] using (Profile.observation_bound ψ T.unstable_origin
      T.mass t (hg.continuous one_pos).measurable
      (fun x => (show |g x| ≤ L by simpa using hg.bound x))
      hu.constant hu.radius hu.support hu.height).2
  simpa [Profile.observe,Profile.mass] using
    (Profile.observation_bound ψ T.unstable_origin T.mass t measurable_const
      (FlowTest.one ψ).bound hu.constant hu.radius hu.support hu.height).2

/-- Reference estimates.
Compare each profile with its mass times the reference observation.
The time increment bound is used only between nonnegative times. -/
structure ReferenceBounds (T : YoungStructure ψ X Y ι) (r : (M → ℝ) → ℝ → ℝ)
    (α R P d : ℝ) : Prop where
  constant : 0 < P
  rate : 0 < d
  bound : ∀ L g, HolderControl g 1 L → ∀ t : ℝ, 0 ≤ t → |r g t| ≤ P*L
  compare : ∀ (u : Profile X Y) K, u.Regular K α R → ∀ L g, HolderControl g 1 L →
    ∀ t : ℝ, 0 ≤ t → |u.observe ψ T.u T.ν t g - u.mass T.ν * r g t| ≤
      P*K*L*Real.exp (-d*t)
  shift : ∀ L g, HolderControl g 1 L → ∀ t s : ℝ, 0 ≤ s → s ≤ t →
    |r g (t-s) - r g t| ≤ P*L*(1+s)*Real.exp (-d*(t-s))

end Flows.Framework

module

public import Flows.Framework.Mixing.Equidistribution

/-! # Signed multiples of regular profiles -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}

/-- Scaling the height norm. Any larger
nonnegative bound can be used, including when the multiplier
vanishes. -/
theorem HeightBound.scale {u : ℝ → ℝ} (h : HeightBound u K) {a : ℝ}
    (hl : |a| * K ≤ L) : HeightBound (fun s => a * u s) L := by
  have hp := mul_nonneg (abs_nonneg a) h.1
  refine ⟨hp.trans hl,?_,?_⟩
  · simp only [mul_pow]
    exact h.2.1.const_mul _
  · simp only [mul_pow,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg a)).trans ?_
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ hp hl 2

/-- Rescaled profile. The unstable plaque
and height support remain fixed. -/
noncomputable def Profile.scale (u : Profile X Y) (a : ℝ) : Profile X Y where
  past := u.past
  value x s := a * u.value x s
  measurable := measurable_const.mul u.measurable
  bounded := by
    obtain ⟨R,K,hr,hk,hs,hu⟩ := u.bounded
    exact ⟨R,|a| * K+1,hr,by positivity,fun x s h => by rw [hs x s h,mul_zero],
      fun x => (hu x).scale (le_add_of_nonneg_right zero_le_one)⟩

omit [MeasurableSpace Y] in
/-- Regularity under scaling. Both differences
are multiplied by the same scalar. -/
theorem Profile.Regular.scale [MetricSpace X] {u : Profile X Y}
    (h : u.Regular K α R) {a : ℝ} (hl : |a| * K ≤ L) (hp : 0 < L) :
    (u.scale a).Regular L α R where
  constant := hp
  exponent := h.exponent
  radius := h.radius
  support x s hs := by simp [Profile.scale,h.support x s hs]
  height x := (h.height x).scale hl
  translate x v hv := by
    simp only [Profile.scale,← mul_sub]
    exact (h.translate x v hv).scale (by rw [← mul_assoc]; gcongr)
  future x z := by
    simp only [Profile.scale,← mul_sub]
    exact (h.future x z).scale (by rw [← mul_assoc]; gcongr)

variable {B : Type*} [MeasurableSpace B]

/-- Scaling a measurable family. Scaling
leaves the delays unchanged. -/
noncomputable def ProfileFamily.scale (U : ProfileFamily B X Y) (a : ℝ) :
    ProfileFamily B X Y where
  delay := U.delay
  profile b := (U.profile b).scale a
  nonneg := U.nonneg
  clock := U.clock
  plaque := U.plaque
  values := measurable_const.mul U.values

/-- Scaling delayed observations. The multiplier
passes through both the height and the future integral. -/
theorem ProfileFamily.delayed_scale (U : ProfileFamily B X Y) (a : ℝ)
    (ψ : BorelFlow M) (o : X × Y → M) (ν : Measure X) (t : ℝ) (g : M → ℝ) (b : B) :
    (U.scale a).delayed ψ o ν t g b = a * U.delayed ψ o ν t g b := by
  simp only [delayed,Profile.observe,scale,Profile.scale,mul_assoc,integral_const_mul]

end Flows.Framework

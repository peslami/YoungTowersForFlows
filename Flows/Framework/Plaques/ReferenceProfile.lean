module

public import Flows.Framework.Plaques.ReferenceSteps

/-! # Reference estimates for a fixed profile -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι}
    {u : Profile X Y} {g : M → ℝ} {r : (M → ℝ) → ℝ → ℝ}
    {K R α L β C P d c q t s J : ℝ}

/-- Rescaling the test.
Only the phase observable is divided by the normalization factor. -/
theorem Profile.observe_div (T : YoungStructure ψ X Y ι) (u : Profile X Y)
    (g : M → ℝ) (t L : ℝ) :
    u.observe ψ T.u T.ν t (fun x => g x / L) = u.observe ψ T.u T.ν t g / L := by
  simp only [Profile.observe,← mul_div_assoc,integral_div]

/-- Unit tests and short shifts suffice.
The fixed reference profile supplies a uniform bound. Only the
comparison and half-unit shift estimates need a decay rate. -/
theorem reference_profile (w : Profile X Y) (hp : 0 < P) (hd : 0 < d)
    (h : ∀ (u : Profile X Y) K, u.Regular K α R → ∀ g, UnitLip g → ∀ t : ℝ, 0 ≤ t →
      |u.observe ψ T.u T.ν t g - u.mass T.ν * w.observe ψ T.u T.ν t g| ≤
        P*K*Real.exp (-d*t))
    (hs : ∀ g, UnitLip g → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → b ≤ 1/2 →
      |w.observe ψ T.u T.ν (a+b) g - w.observe ψ T.u T.ν a g| ≤ P*Real.exp (-d*a)) :
    ∃ A : ℝ, ReferenceBounds T (fun g t => w.observe ψ T.u T.ν t g) α R A d := by
  let _ := T.phase_borel
  obtain ⟨S,B,hS,hB,hw,hv⟩ := w.bounded
  let A := max ((1+2*S)*B) (4*P)
  have hA : 4*P ≤ A := le_max_right _ _
  have hz {g : M → ℝ} {L : ℝ} (hg : HolderControl g 1 L) (hl : L = 0) :
      g = fun _ => 0 := funext fun x => norm_le_zero_iff.mp (hl ▸ hg.bound x)
  refine ⟨A,by linarith,hd,?_,?_,?_⟩
  · intro L g hg t _
    have he := (w.observation_bound ψ T.unstable_origin T.mass t
      (hg.continuous one_pos).measurable
      (fun x => (show |g x| ≤ L by simpa using hg.bound x)) hB hS hw hv).2
    rw [abs_of_nonneg hg.nonneg] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg.nonneg)
  · intro u K hu L g hg t ht
    rcases hg.nonneg.eq_or_lt with hl | hl
    · simp [hz hg hl.symm,← hl,Profile.observe]
    have he := h u K hu _ (hg.unit hl) t ht
    rw [Profile.observe_div T,Profile.observe_div T,← mul_div_assoc,← sub_div,abs_div,
      abs_of_pos (by positivity : 0 < 2*L),div_le_iff₀ (by positivity)] at he
    have hk := hu.constant
    refine he.trans ?_
    calc
      _ = (2*P)*K*L*Real.exp (-d*t) := by ring
      _ ≤ _ := by gcongr; linarith
  · intro L g hg t s ht hst
    rcases hg.nonneg.eq_or_lt with hl | hl
    · simp [hz hg hl.symm,← hl,Profile.observe]
    have he := reference_shift (w := fun a => w.observe ψ T.u T.ν a (fun x => g x / (2*L)))
      hd hp.le (hs _ (hg.unit hl)) ht hst
    rw [Profile.observe_div T,Profile.observe_div T,← sub_div,abs_div,
      abs_of_pos (by positivity : 0 < 2*L),div_le_iff₀ (by positivity)] at he
    refine he.trans ?_
    calc
      _ = (4*P)*L*(1+s)*Real.exp (-d*(t-s)) := by ring
      _ ≤ _ := by gcongr

end Flows.Framework

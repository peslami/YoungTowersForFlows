module

public import Flows.Framework.Plaques.ReferenceMean

/-! # From reference estimates to regular plaque decay -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι}
    {u : Profile X Y} {g : M → ℝ} {r : (M → ℝ) → ℝ → ℝ}
    {K R α L β C P d c q t s J : ℝ}
variable (V : T.Realization) {B : Type*} [MeasurableSpace B]
    {U : ProfileFamily B X Y} {m : Measure B}

/-- Plaque decay from reference estimates.
At negative times the uniform observation estimate suffices.
At nonnegative times first compare with the reference and then
use its convergence to the invariant mean. -/
theorem ReferenceBounds.decay (h : ReferenceBounds T r α R P d)
    (ht : T.ExponentialTail) (ha : 0 < α) (ha' : α ≤ T.ζ/2) (hr : 2 ≤ R) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ LipschitzPlaqueRate T V.phaseMeasure α R C q := by
  obtain ⟨C,q,hC,hq,hd,hm⟩ := h.mean V ht ha ha' hr
  have hp := h.constant
  have hR : 0 < R := by linarith
  refine ⟨max (P+(1+2*R)*C) (2*(1+2*R)),q,by positivity,hq,?_⟩
  intro u K hu L g hg t
  have hl := hg.nonneg
  have hk := hu.constant
  obtain ⟨ho,hu'⟩ := T.observation_bounds hu hg t
  rcases le_total 0 t with he | he
  · refine (abs_sub_le _ (u.mass T.ν * r g t) _).trans ?_
    rw [← mul_sub,abs_mul]
    refine (add_le_add (h.compare u K hu L g hg t he)
      (mul_le_mul hu' (hm L g hg t he) (abs_nonneg _) (by positivity))).trans ?_
    calc
      _ ≤ P*K*L*Real.exp (-q*t) + (1+2*R)*K*(C*L*Real.exp (-q*t)) := by
        gcongr
      _ = (P+(1+2*R)*C)*K*L*Real.exp (-q*t) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hg' : |∫ p, g p ∂V.phaseMeasure| ≤ L := by
      simpa using mean_bound V.phase_invariant.1 hg.bound
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add ho (mul_le_mul hu' hg' (abs_nonneg _) (by positivity))).trans ?_
    have hx : 1 ≤ Real.exp (-q*t) := Real.one_le_exp_iff.mpr (by nlinarith)
    calc
      _ = 2*(1+2*R)*K*L*1 := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Reduction of exponent and radius.
It suffices to construct a reference for small positive exponents
and radii at least two. -/
theorem YoungStructure.Realization.decay_of_reference (ht : T.ExponentialTail)
    (h : ∀ β S : ℝ, 0 < β → β ≤ T.ζ/2 → 2 ≤ S →
      ∃ r P d, ReferenceBounds T r β S P d)
    (ha : 0 < α) (_ha' : α ≤ 1) (_hr : 1 ≤ R) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ LipschitzPlaqueRate T V.phaseMeasure α R P d := by
  let β := min α (T.ζ/2)
  let S := max 2 R
  have hb : 0 < β := lt_min ha (half_pos T.distortion.exponent)
  have hb' : β ≤ T.ζ/2 := min_le_right _ _
  have hs : 2 ≤ S := le_max_left _ _
  obtain ⟨r,P,d,he⟩ := h β S hb hb' hs
  obtain ⟨A,q,hA,hq,hd⟩ := he.decay V ht hb hb' hs
  exact ⟨A,q,hA,hq,fun u K hu => hd u K
    (hu.weaken T.distortion.diameter hb (min_le_left _ _) (le_max_right _ _))⟩

end Flows.Framework

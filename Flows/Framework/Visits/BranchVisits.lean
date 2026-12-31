module

public import Flows.Framework.Towers.YoungExtension
public import Flows.Framework.Towers.WordStrips
public import Flows.Framework.Visits.VisitEquivalence

/-! # Uniform integral lower bounds along a word

For a fixed inverse word, integrate over all futures after that word.
The strip change of variables supplies a positive lower bound independent
of the nonnegative test function.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Visits
variable {X : Type*} {F : X → X} {Z : Set X} {w : X → ℝ} {C c ε : ℝ}
variable {ι Y : Type*} [MeasurableSpace X] [MetricSpace X]
    {B : BranchData X Y ι} {q : ι → X → ℝ} {S : ι → Set X} {ν : Measure X}
    {lam ζ : ℝ}

omit [MeasurableSpace X] in
/-- Positive minimum bound. Compare the logarithm
of the branch weight with its value at one reference future. -/
theorem branch_lower (d : Past.Distortion B q lam ζ C) (z : X) (i : ι) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ q i x := by
  refine ⟨Real.exp (Real.log (q i z)-C), Real.exp_pos _,fun x => ?_⟩
  have h := (le_abs_self _).trans ((d.logs i z x).trans
    (mul_le_of_le_one_right d.constant (Real.rpow_le_one dist_nonneg
      (d.diameter z x) d.exponent.le)))
  exact (Real.exp_monotone (show Real.log (q i z)-C ≤ Real.log (q i x) by linarith)).trans_eq
    (Real.exp_log (d.positive i x))

omit [MetricSpace X] in
/-- Cancellation of a word. Forward returns undo the
inverse branches in reverse order. -/
theorem cancel_word (g : StripLaw B q F S ν) (u : List ι) (x : X) :
    F^[u.length] (B.back u x) = x := by
  exact g.word_right u x

omit [MetricSpace X] in
/-- Measurable inverse word. The first symbol acts
on the initial future. -/
theorem measurable_back (g : StripLaw B q F S ν) (u : List ι) : Measurable (B.back u) := by
  exact g.back_measurable u

/-- Integral over an inverse word. Each additional
branch contributes a positive factor to the lower bound. -/
theorem word_lower (g : StripLaw B q F S ν) (d : Past.Distortion B q lam ζ C)
    (z : X) (u : List ι) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : X → ℝ≥0∞, Measurable f →
      ENNReal.ofReal δ * (∫⁻ x, f (B.back u x) ∂ν) ≤ ∫⁻ x, f x ∂ν := by
  induction u with
  | nil => exact ⟨1,one_pos,fun f _ => by rw [ENNReal.ofReal_one,one_mul]; exact le_rfl⟩
  | cons i u ih =>
    obtain ⟨b,hb,h⟩ := ih
    obtain ⟨a,ha,hl⟩ := branch_lower d z i
    refine ⟨b*a,mul_pos hb ha,fun f hf => ?_⟩
    rw [ENNReal.ofReal_mul hb.le,mul_assoc]
    refine le_trans (mul_le_mul_right ?_ _) (h f hf)
    let v := f ∘ B.back u
    have hv : Measurable v := hf.comp (measurable_back g u)
    refine le_trans ?_ (setLIntegral_le_lintegral (μ := ν) (S i) v)
    rw [g.change i v hv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hl x)) _

omit [MetricSpace X] in
/-- Lower bound at a fixed return length. The
test function is applied after the specified number of returns. -/
def VisitLower (F : X → X) (Z : Set X) (ν : Measure X) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ f : X → ℝ≥0∞, Measurable f →
    ENNReal.ofReal δ * (∫⁻ x, f x ∂ν) ≤ ∫⁻ x in Z, f (F^[k] x) ∂ν

/-- Visit bound for a whole inverse word. Prepending
one symbol on the future side also covers the empty word. -/
theorem visit_lower [Nonempty ι] (g : StripLaw B q F S ν) (d : Past.Distortion B q lam ζ C)
    (z : X) (hz : MeasurableSet Z) (u : List ι) (hu : ∀ x, B.back u x ∈ Z) :
    ∃ k : ℕ, 0 < k ∧ ∃ δ : ℝ, 0 < δ ∧ VisitLower F Z ν k δ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let v := i :: u
  obtain ⟨δ,hδ,h⟩ := word_lower g d z v
  refine ⟨v.length,Nat.succ_pos _,δ,hδ,fun f hf => ?_⟩
  have hm := hf.comp (g.invariant.measurable.iterate v.length)
  rw [← lintegral_indicator hz (fun x => f (F^[v.length] x))]
  have he (x : X) : Z.indicator (f ∘ F^[v.length]) (B.back v x) = f x := by
    rw [indicator_of_mem (show B.back v x ∈ Z from hu (B.inverse i x)),comp_apply,cancel_word g]
  have hw := h (Z.indicator (f ∘ F^[v.length])) (hm.indicator hz)
  simp_rw [he] at hw
  exact hw

end Flows.Framework.Visits

import Flows.Billiards3D.Visits.VisitAngleTail
import Flows.Billiards3D.Visits.VisitTail

/-! # VisitExceptional -/

open Billiard3D MeasureTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {C L lam β : ℝ}

/-- The two separate integral bounds in the proof
of Lemma 19.6, before combining them by Cauchy–Schwarz. -/
def AngleBounds (T : Table) (L : ℝ) : Prop :=
  ∀ m : ℕ, ∃ f g : E3 × E3 → ℝ, Measurable f ∧ Measurable g ∧
    (∀ w : Orbit T, f (w.atSection 0) = w.angles m) ∧
    (∀ w : Orbit T, g (w.atSection 0) = w.rev.angles m) ∧
    (∫⁻ x, ENNReal.ofReal (f x) ∂T.muFlat (offset T)) ≤ ENNReal.ofReal (L^m) ∧
    (∫⁻ x, ENNReal.ofReal (g x) ∂T.muFlat (offset T)) ≤ ENNReal.ofReal (L^m)

/-- Exclude the two large products and the failing
clearance tests at the same word length. -/
theorem AngleBounds.exceptional (h : AngleBounds T L) (hT : T.FiniteHorizon)
    (hl : 0 < L) (hp : PairRates T C lam) (hβ : 0 < β) (hb : β < lam/2) :
    ∀ᶠ m : ℕ in atTop, ∃ E : Set (Phase T), MeasurableSet E ∧
      flat (periodic hT) E ≤ ENNReal.ofReal (3 * exp (-min (β/2) 1*m)) ∧
      ∀ w : Orbit T, w.point (periodic hT) 0 ∉ E → w.Good β (m+1) ∧
        w.angles m ≤ (L * exp 1)^m ∧ w.rev.angles m ≤ (L * exp 1)^m := by
  filter_upwards [tail_tests hT hp hβ hb] with m hm
  obtain ⟨U,hu,hu',hu''⟩ := hm
  obtain ⟨f,g,hf,hg,hf',hg',hi,hj⟩ := h m
  obtain ⟨V,hv,hv',hv''⟩ := angle_tail hT hl hf _ hf'
    (fun w v => (w.angle_translation v m).1) hi
  obtain ⟨W,hw,hw',hw''⟩ := angle_tail hT hl hg _ hg'
    (fun w v => (w.angle_translation v m).2) hj
  refine ⟨U ∪ (V ∪ W),hu.union (hv.union hw),?_,fun w hx =>
    ⟨hu'' w (fun h => hx (.inl h)),hv'' w (fun h => hx (.inr (.inl h))),
      hw'' w (fun h => hx (.inr (.inr h)))⟩⟩
  refine (measure_union_le _ _).trans ((add_le_add hu'
    ((measure_union_le _ _).trans (add_le_add hv' hw'))).trans ?_)
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
    ← ENNReal.ofReal_add (exp_pos _).le (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : exp (-(β/2)*m) ≤ exp (-min (β/2) 1*m) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity))
  have hd : exp (-(m:ℝ)) ≤ exp (-min (β/2) 1*m) := by
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right (min_le_right (β/2) 1)
      (Nat.cast_nonneg (α := ℝ) m)]
  linarith only [he,hd]

end Flows.Billiards3D.Section

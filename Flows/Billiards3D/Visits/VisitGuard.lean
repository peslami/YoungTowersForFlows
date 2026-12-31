import Flows.Billiards3D.Visits.VisitClock
import Flows.Billiards3D.Visits.VisitDelay

/-! # VisitGuard -/

open Billiard3D MeasureTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion Visits

variable {T : Table} {P : Params} {w : WParams} {B C θ K β : ℝ} {N : ℕ}
    {hT : T.FiniteHorizon} {f : ℝ → Phase T → ℝ}

/-- The multiplier agrees with one on the detected
collisions and has a positive lower bound on the entire section. -/
def guard (f : ℝ → Phase T → ℝ) (s : ℝ) (x : Phase T) := max s (f s x)

variable (e : Projected hT P w B N C θ f)
include e

/-- On every measure of the section class the integral of
the positive multiplier is at most the strip bound plus the floor. -/
theorem Projected.guard_step (h : Cutoff.Bounds hT K f) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    {m : ℕ} (hm : C * (1 + log (max 1 K / s) + log s⁻¹) ≤ m) :
    Step (sectionClass hT P w B N) (sectionMap hT P) (guard f s) m ((C+1)*s) := by
  have hL : 1 ≤ max 1 K / s := (le_div_iff₀ hs.1).mpr (by
    rw [one_mul]
    exact hs.2.le.trans (le_max_left _ _))
  have hl (x y) := (h.lipschitz _ hs x y).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_right 1 K) hs.1.le) (dist_nonneg (x := x) (y := y)))
  have hf : Measurable (f s) := by
    suffices h : LipschitzWith ⟨_,zero_le_one.trans hL⟩ (f s) from h.continuous.measurable
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    exact hl x y
  have hb (x) : guard f s x ∈ Icc s 1 :=
    ⟨le_max_left _ _,max_le hs.2.le (h.range s hs x).2⟩
  have hm' : Measurable (guard f s) := measurable_const.max hf
  have hc := e.constant
  refine e.recovery_step hm' hL hs.1
    (mul_nonneg (by linarith) hs.1.le) hb ?_ ?_ m hm
  · intro x _ y _
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self,abs_zero]
    exact max_le ((abs_nonneg _).trans (hl x y)) (hl x y)
  intro ν hn
  have hu := (e.unit ν hn).1
  have : IsFiniteMeasure ν := ⟨by rw [hu]; simp⟩
  have hi : Integrable (guard f s) ν := Integrable.of_bound hm'.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hs.1.le.trans (hb x).1)]
      exact (hb x).2)
  have hi' : Integrable (f s) ν := Integrable.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h.range _ hs x).1]
      exact (h.range _ hs x).2)
  have ht : (∫ x, guard f s x ∂ν) ≤ ∫ x, s + f s x ∂ν :=
    integral_mono hi ((integrable_const s).add hi') fun x =>
      max_le (le_add_of_nonneg_right (h.range _ hs x).1) (le_add_of_nonneg_left hs.1.le)
  rw [integral_add (integrable_const s) hi',integral_const,Measure.real,hu,ENNReal.toReal_one,
    one_smul] at ht
  linarith only [ht,e.strip ν hn _ hs]

/-- One integer spacing works for all sufficiently large
scales and all later transport times. -/
theorem Projected.guard_steps (h : Cutoff.Bounds hT K f) (hb : 0 < β) :
    ∃ A k : ℕ, 5 ≤ A ∧ ∀ l : ℕ, k < l →
      Visits.radius β l ∈ Ioo (0:ℝ) 1 ∧ ∀ m : ℕ, A*l ≤ m →
      Step (sectionClass hT P w B N) (sectionMap hT P) (guard f (Visits.radius β l))
        m ((3*(C+1))*exp (-(2*(β/2))*l)) := by
  obtain ⟨A,k,hA,hd⟩ := delay hb e.constant (le_max_left 1 K)
  refine ⟨A,k,hA,fun l hl => ⟨(hd l hl).1,?_⟩⟩
  intro m hm
  rw [show 2*(β/2) = β by ring,show 3*(C+1)*exp (-β*l) = (C+1)*Visits.radius β l by
    unfold Visits.radius; ring]
  exact e.guard_step h (hd l hl).1 ((hd l hl).2.trans (by exact_mod_cast hm))

end Flows.Billiards3D.Section

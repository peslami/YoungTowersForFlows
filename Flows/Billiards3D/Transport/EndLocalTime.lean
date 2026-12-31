import Flows.Billiards3D.Transport.EndLocal

/-! # Time window for an active observation -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.EndLocal
open Motion
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x y : X} {σ L t s r : ℝ}
  {hT : T.FiniteHorizon} {g : Phase T → ℝ} {initial : Bool}

/-- Unit bound for the time window. -/
theorem delta_bound (T : Table) (P : Params) (initial : Bool) (t s : ℝ) (x : X) :
    |delta T P initial t s x| ≤ 1 := by
  have hh : (if initial then 1 else ramp ((t-s+P.sf)/P.sf)) ∈ Icc (0:ℝ) 1 := by
    split
    · exact ⟨zero_le_one,le_rfl⟩
    exact ramp_range _
  unfold delta
  have hn := ramp_range ((t-s-T.tau1 x)/P.sf)
  rw [abs_le]
  constructor <;> linarith [hh.1,hh.2,hn.1,hn.2]

/-- The observation precedes the second collision.
On the initial plane the observation time must follow the plane time. -/
theorem window (h : delta T P initial t s x ≠ 0) (hi : initial = true → s ≤ t) :
    (if initial then 0 else -P.sf) ≤ t-s ∧ t-s < T.tau1 x + P.sf := by
  have hp := P.sf_pos
  have hn := T.tau1_nonneg x
  unfold delta ramp at h
  constructor
  · split
    · exact sub_nonneg.mpr (hi ‹_›)
    rename_i he
    by_contra! ht
    rw [ite_eq_right he,max_eq_right (div_nonpos_of_nonpos_of_nonneg
      (show t-s+P.sf ≤ 0 by linarith) hp.le),
      max_eq_right (div_nonpos_of_nonpos_of_nonneg
      (show t-s-T.tau1 x ≤ 0 by linarith) hp.le),sub_self] at h
    contradiction
  by_contra! ht
  have h₁ : ∀ r : ℝ, P.sf ≤ r → min 1 (max (r/P.sf) 0) = 1 :=
    fun _ hr => min_eq_left (((le_div_iff₀ hp).mpr (by simpa using hr)).trans (le_max_left _ _))
  rw [h₁ _ (by linarith : P.sf ≤ t-s+P.sf),
    h₁ _ (by linarith : P.sf ≤ t-s-T.tau1 x),ite_self,sub_self] at h
  contradiction

/-- Changes in both impact clocks.
The difference uses the next absolute impact time, avoiding a repeated
loss from the shift to the section. -/
theorem delta_gap (T : Table) (P : Params) (initial : Bool) (t s r : ℝ) (x y : X) :
    |delta T P initial t s x - delta T P initial t r y| ≤
      (|s-r| + |(s+T.tau1 x)-(r+T.tau1 y)|)/P.sf := by
  have hp := P.sf_pos
  have hh : |(if initial then 1 else ramp ((t-s+P.sf)/P.sf)) -
      (if initial then 1 else ramp ((t-r+P.sf)/P.sf))| ≤ |s-r|/P.sf := by
    split
    · simp only [sub_self,abs_zero]; positivity
    refine (ramp_gap _ _).trans_eq ?_
    rw [← sub_div,abs_div,abs_of_pos hp,add_sub_add_right_eq_sub,sub_sub_sub_cancel_left,abs_sub_comm]
  unfold delta
  rw [sub_sub_sub_comm,add_div |s-r|]
  refine (abs_sub _ _).trans (add_le_add hh ((ramp_gap _ _).trans_eq ?_))
  rw [← sub_div,abs_div,abs_of_pos hp,sub_sub (t) s,sub_sub t r,sub_sub_sub_cancel_left,abs_sub_comm]

end Flows.Billiards3D.Front.EndLocal

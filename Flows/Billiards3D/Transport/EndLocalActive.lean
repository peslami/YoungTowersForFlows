import Flows.Billiards3D.Transport.EndLocalPost

/-! # Observation on the active part of the time window -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.EndLocal
open Motion
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x y : X} {σ L t s r : ℝ}
  {hT : T.FiniteHorizon} {g : Phase T → ℝ} {initial : Bool}

open Smoothing
local notation "J" => (E3 × E3) × ℝ
variable {a b c : J} {τ R : ℝ} {o : E3}

/-- Uniform observation constant. -/
def observation (T : Table) (P : Params) :=
  1 + depth P + ((1+P.sf)*jump T P + 2*duration T P)

/-- Comparison for an active test.
The pre-collision estimate uses a common clock. The comparison across
an impact uses the time regularity of the flow test. -/
theorem active {K : Set J} (h : Slice T P initial t σ K) (ha : T.Adm P)
    (hg : FlowTest (flow hT) L g) (hx : a ∈ K) (hy : b ∈ K)
    (ht : |a.2-τ| ≤ 1)
    (hh : delta T P initial t a.2 a.1 ≠ 0) (hh' : delta T P initial t b.2 b.1 ≠ 0)
    {d : ℝ} (hd : dist (Smoothing.chart τ a) (Smoothing.chart τ b) ≤ d)
    (he : |a.2+T.tau1 a.1-(b.2+T.tau1 b.1)| ≤ duration T P*d) :
    |read hT g t a.1 a.2-read hT g t b.1 b.2| ≤ L*(observation T P*d) := by
  obtain ⟨hp,_,hi,hp'⟩ := regular ha h hx
  obtain ⟨hq,_,hj,hq'⟩ := regular ha h hy
  obtain ⟨h₁,h₂⟩ := window hh hi
  have h₃ := (window hh' hj).2
  have h₄ : t ≤ a.2+T.tau1 a.1+P.sf := by linarith
  have h₅ : t ≤ b.2+T.tau1 b.1+P.sf := by linarith
  have hL := zero_le_one.trans hg.constant
  have hd' := dist_nonneg.trans hd
  have hD : 0 ≤ duration T P := by linarith [duration_le T P]
  have ht₀ : 0 ≤ depth P := by unfold depth; linarith [P.sf_pos,P.τmax_pos]
  have hn : 0 ≤ normalCost T P := (inv_pos.mpr T.rmin_pos).le.trans (le_max_left _ _)
  have hj₀ : 0 ≤ jump T P := by unfold jump; positivity
  have hf := P.sf_pos
  have hw : L*((1+P.sf)*‖T.post a.1-T.post b.1‖ +
      2*|a.2+T.tau1 a.1-(b.2+T.tau1 b.1)|) ≤ L*(observation T P*d) := by
    refine mul_le_mul_of_nonneg_left ?_ hL
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (impact_gap ha hp hq ht hd he) (by positivity))
      (mul_le_mul_of_nonneg_left he (by positivity))).trans ?_
    unfold observation
    linarith only [mul_nonneg (show 0 ≤ 1+depth P by positivity) hd']
  rcases le_or_gt (a.2+T.tau1 a.1) t with h₆|h₆
  · exact (crossing ha hg hp hq h₄ h₅ h₆).trans hw
  rcases le_or_gt (b.2+T.tau1 b.1) t with h₇|h₇
  · rw [abs_sub_comm]
    rw [norm_sub_rev,abs_sub_comm (a.2+T.tau1 a.1)] at hw
    exact (crossing ha hg hq hp h₅ h₄ h₇).trans hw
  have ht₁ : -P.sf ≤ t-a.2 := by split at h₁ <;> linarith
  have hl := absolute ht (show t-a.2 ∈ Icc (-P.sf) P.τmax from
    ⟨ht₁,by linarith [(ha.const.flight _ hp).2]⟩)
  refine (free_gap hg hp hq (before ha hp' hi hh h₆) (before ha hq' hj hh' h₇) τ).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul ?_ hd dist_nonneg ?_) hL)
  · exact (add_le_add le_rfl hl).trans (le_add_of_nonneg_right (by positivity))
  unfold observation
  positivity

/-- Positivity of the observation bound. -/
theorem observation_pos (T : Table) (P : Params) : 0 < observation T P := by
  have hD : 0 ≤ duration T P := by linarith [duration_le T P]
  have hn : 0 ≤ normalCost T P := (inv_pos.mpr T.rmin_pos).le.trans (le_max_left _ _)
  have := P.sf_pos
  have := P.τmax_pos
  unfold observation jump depth
  positivity

/-- A product extended across its zero set.
A difference estimate for the second factor is needed only where both
first factors are nonzero. -/
theorem extended {u v p q C D : ℝ} (hd : 0 ≤ D)
    (hv : |v| ≤ 1) (hp : |p| ≤ 1) (hq : |q| ≤ 1)
    (he : |u-v| ≤ C) (hg : u ≠ 0 → v ≠ 0 → |p-q| ≤ D) :
    |u*p-v*q| ≤ C+D := by
  by_cases h : u = 0
  · rw [h,zero_mul,zero_sub,abs_neg,abs_mul]
    rw [h,zero_sub,abs_neg] at he
    exact (mul_le_of_le_one_right (abs_nonneg _) hq).trans (he.trans (le_add_of_nonneg_right hd))
  by_cases k : v = 0
  · rw [k,zero_mul,sub_zero,abs_mul]
    rw [k,sub_zero] at he
    exact (mul_le_of_le_one_right (abs_nonneg _) hp).trans (he.trans (le_add_of_nonneg_right hd))
  exact (mul_gap hv hp).trans (add_le_add he (hg h k))

end Flows.Billiards3D.Front.EndLocal

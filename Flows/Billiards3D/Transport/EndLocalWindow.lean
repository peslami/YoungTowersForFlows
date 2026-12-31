import Flows.Billiards3D.Transport.EndLocalActive

/-! # Extending by zero through both time cutoffs -/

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

/-- Observation with the time cutoff alone. -/
def piece (hT : T.FiniteHorizon) (P : Params) (initial : Bool) (t : ℝ)
    (g : Phase T → ℝ) (a : J) :=
  delta T P initial t a.2 a.1 * read hT g t a.1 a.2

/-- Unit bound for the time-trimmed test. -/
theorem piece_bound (hg : FlowTest (flow hT) L g) (P : Params) (initial : Bool) (t : ℝ) (a : J) :
    |piece hT P initial t g a| ≤ 1 := by
  rw [piece,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg.bound _)).trans (delta_bound _ _ _ _ _ _)

/-- Pair of retained rays.
The given next obstacle is common to both rays. -/
theorem retained {K : Set J} {i : Fin T.k} {z : Fin 3 → ℤ}
    (h : Slice T P initial t σ K) (ha : T.Adm P) (hs : σ ∈ Ioc (0:ℝ) (1/2))
    (hg : FlowTest (flow hT) L g) (hx : a ∈ K) (hy : b ∈ K)
    (ht : |a.2-τ| ≤ 1) (ht' : |b.2-τ| ≤ 1)
    (hc : Guard.globalCut T P σ a.1 ≠ 0) (hc' : Guard.globalCut T P σ b.1 ≠ 0)
    (hz : T.IsCol a.1 i z (T.tau1 a.1)) (hz' : T.IsCol b.1 i z (T.tau1 b.1))
    (hw : |a.2-b.2| ≤ duration T P * dist (Smoothing.chart τ a) (Smoothing.chart τ b) / σ) :
    |piece hT P initial t g a-piece hT P initial t g b| ≤
      (2*duration T P/P.sf + observation T P)*L *
        (dist (Smoothing.chart τ a) (Smoothing.chart τ b) / σ) := by
  let d := dist (Smoothing.chart τ a) (Smoothing.chart τ b) / σ
  have hd : 0 ≤ d := div_nonneg dist_nonneg hs.1.le
  have hL := zero_le_one.trans hg.constant
  have hD : 0 ≤ duration T P := by linarith [duration_le T P]
  have hf := P.sf_pos
  have ho := observation_pos T P
  have he := next_gap ha hs ht ht' (regular ha h hx).1 (regular ha h hy).1 hc hc' hz hz'
  rw [mul_div_assoc] at he hw
  have hk := (delta_gap T P initial t a.2 b.2 a.1 b.1).trans
    (div_le_div_of_nonneg_right (add_le_add hw he) hf.le)
  refine (extended (D := L*(observation T P*d)) (by positivity) (delta_bound _ _ _ _ _ _)
    (hg.bound _) (hg.bound _) hk ?_).trans ?_
  · exact fun h₁ h₂ => active h ha hg hx hy ht h₁ h₂
      (le_div_self dist_nonneg hs.1 (by linarith [hs.2])) he
  change (duration T P*d+duration T P*d)/P.sf + _ ≤ _*d
  have hb := le_mul_of_one_le_right (show 0 ≤ 2*duration T P/P.sf*d by positivity) hg.constant
  rw [show (duration T P*d+duration T P*d)/P.sf = 2*duration T P/P.sf*d by ring]
  linarith only [hb]

end Flows.Billiards3D.Front.EndLocal

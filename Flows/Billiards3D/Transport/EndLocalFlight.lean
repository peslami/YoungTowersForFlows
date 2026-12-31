import Flows.Billiards3D.Transport.EndLocalTime

/-! # Endpoints before and after the next collision -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.EndLocal
open Motion
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x y : X} {σ L t s r : ℝ}
  {hT : T.FiniteHorizon} {g : Phase T → ℝ} {initial : Bool}

/-- Forward observation with its absolute clock. -/
def read (hT : T.FiniteHorizon) (g : Phase T → ℝ) (t : ℝ) (x : X) (s : ℝ) :=
  g ((flow hT).act (t-s) (project hT x))

/-- Preceding free segment.
Negative durations can occur only on the shifted section. -/
theorem past (ha : T.Adm P) (hx : x ∈ T.Sigma P.sf) (hr : -P.sf ≤ r) (hr' : r ≤ 0) :
    act T r x = flow0 r x := by
  obtain ⟨w,hw,rfl⟩ := hx
  rw [← positive T P.sf_pos.le,Motion.add ha.const.finiteHorizon (M_subset_Omega hw),
    positive T (by linarith : 0 ≤ r+P.sf),positive T P.sf_pos.le,
    ha.const.sep.flow_eq (show r+P.sf < P.τmin by linarith [P.sf_lt_τmin]) hw,
    ha.const.sep.flow_eq P.sf_lt_τmin hw,flow0_flow0,add_comm]

/-- Free flight before the impact. -/
theorem before (ha : T.Adm P) (hs : initial = false → x ∈ T.Sigma P.sf)
    (hi : initial = true → s ≤ t) (hd : delta T P initial t s x ≠ 0)
    (ht : t < s+T.tau1 x) : act T (t-s) x = flow0 (t-s) x := by
  rcases le_or_gt 0 (t-s) with hw | hw
  · rw [positive T hw,flow_eq_flow0 (show ¬ T.ColBy x (t-s) from
      fun h => (show t-s < T.tau1 x by linarith).not_ge h.2)]
  have hz : initial = false := by
    cases initial
    · rfl
    linarith [hi rfl]
  have he := (window hd hi).1
  rw [hz] at he
  exact past ha (hs hz) he hw.le

/-- Free flight after the impact. -/
theorem after (ha : T.Adm P) (hx : x ∈ T.Omega)
    (ht : s+T.tau1 x ≤ t) (hu : t ≤ s+T.tau1 x+P.sf) :
    act T (t-s) x = flow0 (t-(s+T.tau1 x)) (T.post x) := by
  have hc := (ha.const.flight x hx).1
  have hp := MPos_subset_M (post_mem_MPos hc hx.2.1)
  have he := ha.const.sep.not_colBy hp
    (show t-s-T.tau1 x < P.τmin by linarith [P.sf_lt_τmin])
  rw [positive T (show 0 ≤ t-s by linarith [T.tau1_nonneg x]),
    flow_of_colBy (n := 0) (show T.ColBy x (t-s) from ⟨hc,by linarith⟩) he,
    flow_eq_flow0 he,sub_sub]

end Flows.Billiards3D.Front.EndLocal

import Flows.Billiards3D.Transport.EndLocalTangency

/-! # Clock variation at a retained impact -/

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

variable {i : Fin T.k} {z : Fin 3 → ℤ}

/-- Next contact in the simultaneous chart. -/
theorem future (ha : T.Adm P) (hs : σ ∈ Ioc (0:ℝ) (1/2))
    (ht : |a.2-τ| ≤ 1) (hp : a.1 ∈ T.Omega)
    (hc : Guard.globalCut T P σ a.1 ≠ 0) (hz : T.IsCol a.1 i z (T.tau1 a.1)) :
    let x := Smoothing.chart τ a
    let u := a.2+T.tau1 a.1-τ
    ‖x.2‖ = 1 ∧ ‖x.1-T.ctr i z‖ ≤ radius P ∧
      ‖x.1+u • x.2-T.ctr i z‖ = T.radius i ∧ speed T*σ ≤ -(u+tanS (T.ctr i z) x) := by
  have hu : T.tau1 a.1 ≤ P.τmax := (ha.const.flight _ hp).2
  have hn := hp.2.1
  refine ⟨hn,near ha hn ht ⟨by linarith [P.sf_pos,hz.1],hu⟩ hz.2.1,?_,?_⟩
  · exact (congrArg (fun y => ‖y-T.ctr i z‖) (point a τ _)).trans hz.2.1
  rw [root_eq hn,← radial hn]
  have hh := (Guard.incidence hs.1 hn (hit hz) hu hc).1
  have hj := norm_line_sq (c := T.ctr i z) (r := T.radius i) hn (T.tau1 a.1)
  rw [hz.2.1] at hj
  have hv := hz.2.2
  rw [← radial hn] at hv
  exact (mul_le_of_le_one_left hs.1.le (show speed T ≤ 1 from min_le_left _ _)).trans
    (by nlinarith [hs.1,hs.2])

/-- Absolute impact time for two retained points. -/
theorem next_gap (ha : T.Adm P) (hs : σ ∈ Ioc (0:ℝ) (1/2))
    (ht : |a.2-τ| ≤ 1) (ht' : |b.2-τ| ≤ 1)
    (hx : a.1 ∈ T.Omega) (hy : b.1 ∈ T.Omega)
    (hc : Guard.globalCut T P σ a.1 ≠ 0) (hc' : Guard.globalCut T P σ b.1 ≠ 0)
    (hz : T.IsCol a.1 i z (T.tau1 a.1)) (hz' : T.IsCol b.1 i z (T.tau1 b.1)) :
    |a.2+T.tau1 a.1-(b.2+T.tau1 b.1)| ≤ duration T P *
      dist (Smoothing.chart τ a) (Smoothing.chart τ b) / σ := by
  obtain ⟨hp,hq,hr,hu⟩ := future ha hs ht hx hc hz
  obtain ⟨hp',hq',hr',hu'⟩ := future ha hs ht' hy hc' hz'
  have he := clock_gap (speed_range T hs) hp hp' hq hq' hr hr'
    (.inr ⟨hu,(speed_range T hs).1.le.trans hu'⟩)
  rw [sub_sub_sub_cancel_right] at he
  exact he.trans (duration_bound T P hs dist_nonneg)

end Flows.Billiards3D.Front.EndLocal

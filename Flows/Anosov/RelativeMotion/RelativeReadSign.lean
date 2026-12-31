module

public import Flows.Anosov.RelativeMotion.RelativeReadOverlap
public import Flows.Anosov.Orientation.OrientationSigns

/-! # Signs of coordinate changes -/

@[expose] public section
open Set Metric Filter
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {V : Volume M} {b c : Flow.Chart M} {p : M} {z : Coordinates}
    {U W : Passage.Box A} {T r : ℝ} {u : ℝ × ℝ}

/-- Two sign conventions.
Compare at a nonzero real number. -/
theorem transition_sign {a : ℝ} (ha : a ≠ 0) : Real.sign a = Orientation.sign a := by
  rcases ha.lt_or_gt with h|h
  · simp [Real.sign_of_neg h,Orientation.sign,h.not_gt]
  simp [Real.sign_of_pos h,Orientation.sign,h]

/-- Magnitude of the disk sign.
Use nonvanishing of oriented area. -/
theorem diskSign_abs (h : Reference A V) (U : Passage.Box A) : |diskSign V U| = 1 := by
  have h₀ : (0:Coordinates) ∈ closedBall 0 (2*U.r) :=
    mem_closedBall_self (by linarith [U.pos])
  have hn : oriented V U.b 0 ≠ 0 :=
    h.nonzero _ _ (frame_independent U.adapted (U.outer h₀))
  rw [diskSign,transition_sign hn,Orientation.sign_abs]

/-- Signs on an overlap.
Include both coordinate signs in the transition. -/
theorem read_sign (hv : Reference A V) (hp : p ∈ U.core) (hq : p ∈ W.core)
    (h : Projects U W (U.b p).2 (U.b p).1 r) (hr : 0 < r) :
    let a := deriv (firstMap A U.b W.b (U.b p).2 ((U.b p).1,0)) (U.b p).1.1
    let b := deriv (secondMap A U.b W.b (U.b p).2 ((U.b p).1,0)) (U.b p).1.2
    a ≠ 0 ∧ b ≠ 0 ∧ diskSign V U = Real.sign a * Real.sign b * diskSign V W := by
  intro a b
  have he : oriented V U.b (U.b p) = a*b*oriented V W.b (W.b p) :=
    read_orientation V hp.1 hq.1 h hr
  have hU : oriented V U.b (U.b p) ≠ 0 :=
    hv.nonzero _ _ (frame_independent U.adapted (U.b.map_source hp.1))
  have hW : oriented V W.b (W.b p) ≠ 0 :=
    hv.nonzero _ _ (frame_independent W.adapted (W.b.map_source hq.1))
  have hab : a*b ≠ 0 := left_ne_zero_of_mul (he ▸ hU : a*b*oriented V W.b (W.b p) ≠ 0)
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  refine ⟨ha,hb,?_⟩
  have hI {D : Passage.Box A} (hd : p ∈ D.core) : D.b p ∈ closedBall (0:Coordinates) (2*D.r) :=
    closedBall_subset_closedBall (by linarith [D.pos] : D.r ≤ 2*D.r) (ball_subset_closedBall hd.2)
  rw [diskSign_eq hv U (hI hp),diskSign_eq hv W (hI hq),transition_sign hU,
    transition_sign hW,transition_sign ha,transition_sign hb,he,
    Orientation.sign_mul hab hW,Orientation.sign_mul ha hb]

end Flows.Anosov.Relative

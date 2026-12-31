import Flows.Billiards3D.Transport.EndLocalRead

/-! # Comparing observations across a collision -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.EndLocal
open Motion
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x y : X} {σ L t s r : ℝ}
  {hT : T.FiniteHorizon} {g : Phase T → ℝ} {initial : Bool}

/-- Post-collision comparison.
When one orbit has not reached its impact, advance the observation on
that orbit to its impact. The test controls this change in time. -/
theorem crossing (ha : T.Adm P) (hg : FlowTest (flow hT) L g)
    (hx : x ∈ T.Omega) (hy : y ∈ T.Omega)
    (hx' : t ≤ s+T.tau1 x+P.sf) (hy' : t ≤ r+T.tau1 y+P.sf)
    (ht : s+T.tau1 x ≤ t) :
    |read hT g t x s-read hT g t y r| ≤
      L*((1+P.sf)*‖T.post x-T.post y‖ + 2*|(s+T.tau1 x)-(r+T.tau1 y)|) := by
  let b := max t (r+T.tau1 y)
  have h₁ : b ≤ r+T.tau1 y+P.sf :=
    max_le hy' (le_add_of_nonneg_right P.sf_pos.le)
  have h₂ : r+T.tau1 y ≤ b := le_max_right _ _
  have h₃ : t ≤ b := le_max_left _ _
  have hL := zero_le_one.trans hg.constant
  have hb : |b-t| ≤ |(s+T.tau1 x)-(r+T.tau1 y)| ∧
      |t-(s+T.tau1 x)-(b-(r+T.tau1 y))| ≤ |(s+T.tau1 x)-(r+T.tau1 y)| := by
    have h := abs_le.mp (le_refl |(s+T.tau1 x)-(r+T.tau1 y)|)
    unfold b
    rw [abs_le,abs_le]
    rcases le_total t (r+T.tau1 y) with h'|h'
    · rw [max_eq_right h']; constructor <;> constructor <;> linarith
    rw [max_eq_left h']; constructor <;> constructor <;> linarith
  have hh : |read hT g t x s-read hT g b y r| ≤
      L*((1+P.sf)*‖T.post x-T.post y‖+|(s+T.tau1 x)-(r+T.tau1 y)|) := by
    unfold read
    rw [flow_lift hT _ hx,flow_lift hT _ hy]
    refine (hg.space _ _).trans (mul_le_mul_of_nonneg_left
      ((proj_le hT (physical_omega (maps hx _)) (physical_omega (maps hy _))).trans ?_) hL)
    rw [after ha hx ht hx',after ha hy h₂ h₁]
    have hp := (post_mem_Omega (ha.const.flight y hy).1 hy.2.1).2.1
    refine (flight_gap _ _ hp _ _).trans (add_le_add ?_ hb.2)
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (by rw [abs_of_nonneg (sub_nonneg.mpr ht)]; linarith)) (norm_nonneg _)
  refine (abs_sub_le _ (read hT g b y r) _).trans ?_
  refine (add_le_add hh ((time_gap hg b t y r).trans (mul_le_mul_of_nonneg_left hb.1 hL))).trans_eq ?_
  ring

end Flows.Billiards3D.Front.EndLocal

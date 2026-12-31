import Flows.Billiards3D.Rotation.SmoothFlight
import Flows.Billiards3D.Transport.EndLocalFlight

/-! # Observation bounds along straight segments -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.EndLocal
open Motion
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x y : X} {σ L t s r : ℝ}
  {hT : T.FiniteHorizon} {g : Phase T → ℝ} {initial : Bool}

open Smoothing

/-- Clock stability of a flow test. -/
theorem time_gap (hg : FlowTest (flow hT) L g) (t r : ℝ) (x : X) (s : ℝ) :
    |read hT g t x s-read hT g r x s| ≤ L*|t-r| := by
  unfold read
  rw [show t-s = (t-r)+(r-s) by ring,(flow hT).add]
  exact hg.time _ _

/-- Spatial comparison in the lifted phase space. -/
theorem space_gap (hg : FlowTest (flow hT) L g) (hx : x ∈ T.Omega) (hy : y ∈ T.Omega)
    (t s r : ℝ) :
    |read hT g t x s-read hT g t y r| ≤ L*‖act T (t-s) x-act T (t-r) y‖ := by
  unfold read
  rw [flow_lift hT _ hx,flow_lift hT _ hy]
  exact (hg.space _ _).trans (mul_le_mul_of_nonneg_left
    (proj_le hT (physical_omega (maps hx _)) (physical_omega (maps hy _)))
    (zero_le_one.trans hg.constant))

/-- Straight segments with different durations. -/
theorem flight_gap (x y : X) (hy : ‖y.2‖ = 1) (s r : ℝ) :
    ‖flow0 s x-flow0 r y‖ ≤ (1+|s|)*‖x-y‖ + |s-r| := by
  have hx := norm_fst_le (x-y)
  have hp := norm_snd_le (x-y)
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff]
  simp only [flow0]
  constructor
  · rw [add_sub_add_comm,show s • x.2-r • y.2 = s • (x.2-y.2)+(s-r) • y.2 by
      rw [smul_sub,sub_smul]; abel]
    refine (norm_add_le _ _).trans ((add_le_add hx (norm_add_le _ _)).trans ?_)
    rw [norm_smul,norm_smul,hy,mul_one,Real.norm_eq_abs,Real.norm_eq_abs]
    rw [add_mul,one_mul,add_assoc]
    exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg _)) le_rfl)
  exact hp.trans ((le_mul_of_one_le_left (norm_nonneg _)
    (le_add_of_nonneg_right (abs_nonneg s))).trans (le_add_of_nonneg_right (abs_nonneg _)))

/-- Free simultaneous observations in a fixed chart. -/
theorem free_gap (hg : FlowTest (flow hT) L g) (hx : x ∈ T.Omega) (hy : y ∈ T.Omega)
    (h₁ : act T (t-s) x = flow0 (t-s) x) (h₂ : act T (t-r) y = flow0 (t-r) y) (τ : ℝ) :
    |read hT g t x s-read hT g t y r| ≤ L*((1+|t-τ|)*
      dist (chart τ (x,s)) (chart τ (y,r))) := by
  have he (x : X) (s : ℝ) : flow0 (t-s) x = flow0 (t-τ) (chart τ (x,s)) := by
    have hh : chart τ (x,s) = flow0 (τ-s) x := by
      simp [Smoothing.chart,flow0,← neg_sub s τ,sub_eq_add_neg]
      module
    rw [hh,flow0_flow0,show τ-s+(t-τ) = t-s by ring]
  refine (space_gap hg hx hy t s r).trans ?_
  rw [h₁,h₂,he x,he y,dist_eq_norm]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hg.constant)
  simpa only [sub_self,abs_zero,add_zero] using
    flight_gap (chart τ (x,s)) (chart τ (y,r)) hy.2.1 (t-τ) (t-τ)

end Flows.Billiards3D.Front.EndLocal

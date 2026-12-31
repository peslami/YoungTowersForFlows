module

public import Flows.Anosov.Plante.PlanteSpeed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Elapsed time in the integral atlas -/

@[expose] public section
open Set Filter Metric Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {d : ℝ} {i j k : ι} {x : M}
    (G : F.Integral)
open MeasureTheory intervalIntegral
variable {s t : ℝ}

/-- Elapsed time.
Integrate the common speed along an orbit. -/
def elapsed (p : M) (t : ℝ) := ∫ u in (0:ℝ)..t, G.speed (A.act u p)

/-- Initial value.
The integral over a point vanishes. -/
theorem elapsed_zero (p : M) : G.elapsed p 0 = 0 := by simp [elapsed]

/-- Joint continuity.
Control the integral uniformly using the upper bound on the speed. -/
theorem elapsed_continuous : Continuous (Function.uncurry G.elapsed) :=
  continuous_parametric_primitive_of_continuous (f := fun p u => G.speed (A.act u p))
    (G.continuous_speed.comp (A.joint.comp continuous_swap))

/-- Integrability on segments.
Compose the continuous speed with the orbit. -/
theorem integrable (p : M) (s t : ℝ) :
    IntervalIntegrable (fun u => G.speed (A.act u p)) volume s t :=
  (G.continuous_speed.comp (A.joint.comp
    (continuous_id.prodMk (continuous_const (y := p))))).intervalIntegrable s t

/-- Additivity of elapsed time.
Translate the second segment to the orbit through the intermediate point. -/
theorem elapsed_add (p : M) (t s : ℝ) :
    G.elapsed p (s+t) = G.elapsed p t + G.elapsed (A.act t p) s := by
  have h := integral_comp_add_right (fun u => G.speed (A.act u p)) (a := 0) (b := s) t
  simp only [zero_add] at h
  unfold elapsed
  simp only [A.add]
  rw [h,integral_add_adjacent_intervals (G.integrable p 0 t) (G.integrable p t (s+t))]

/-- Two-sided estimates.
Integrate the pointwise speed bounds over the prescribed interval. -/
theorem elapsed_bounds (p : M) (hst : s ≤ t) :
    G.elapsed p t - G.elapsed p s ∈ Icc (t-s) ((t-s)*G.D) := by
  have he : G.elapsed p t - G.elapsed p s = ∫ u in s..t, G.speed (A.act u p) := by
    rw [elapsed,elapsed,← integral_add_adjacent_intervals (G.integrable p 0 s)
      (G.integrable p s t),add_sub_cancel_left]
  rw [he]
  constructor
  · simpa using integral_mono_on hst (intervalIntegrable_const (c := (1:ℝ)))
      (G.integrable p s t) (fun u _ => (G.bounds (A.act u p)).1)
  simpa using integral_mono_on hst (G.integrable p s t) (intervalIntegrable_const (c := G.D))
    (fun u _ => (G.bounds (A.act u p)).2)

/-- Derivative along an orbit.
Identify the derivative of the local reading with the common speed. -/
theorem along (p : M) (ht : A.act t p ∈ F.U i) :
    HasDerivAt (fun u => G.f i (A.act u p)) (G.speed (A.act t p)) t := by
  have h := G.local_derivative ht
  rw [G.speed_eq ht]
  have hd : HasDerivAt (fun z => G.f i (A.act z (A.act t p))) (rate A (G.f i) (A.act t p))
      ((fun u => u - t) t) := by simpa using h
  simpa only [Function.comp_def,A.add,sub_add_cancel,one_smul] using
    hd.scomp (h := fun u => u - t) t ((hasDerivAt_id' t).sub_const t)

/-- Local variation of the clock.
Compare the increment of the reading with the integral of its derivative. -/
theorem local_change (p : M) (ht : A.act t p ∈ F.U i) :
    ∀ᶠ s in 𝓝 t, G.elapsed p s - G.elapsed p t =
      G.f i (A.act s p) - G.f i (A.act t p) := by
  have hc : ContinuousAt (fun s => A.act s p) t :=
    (A.trajectories p t).mdifferentiableAt.continuousAt
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (hc ((F.openU i).mem_nhds ht))
  filter_upwards [Metric.ball_mem_nhds t hr] with s hs
  have hu := (convex_ball t r).ordConnected.uIcc_subset (mem_ball_self hr) hs
  rw [elapsed,elapsed,← integral_add_adjacent_intervals (G.integrable p 0 t)
    (G.integrable p t s),add_sub_cancel_left]
  exact integral_eq_sub_of_hasDerivAt (fun u h => G.along p (he (hu h))) (G.integrable p t s)

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral

module

public import Flows.Anosov.RelativeMotion.RelativeArcDerivative

/-! # Parametrization of a lifted unstable interval -/

@[expose] public section
open Set Real Metric Manifold Bundle Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Flow.Adapted
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {x y u v t r C : ℝ} {I : Set ℝ}

/-- Arc height.
Use the strong unstable lift from the reference label. -/
def arcTime (U : Box A) (x y u : ℝ) := A.advance U.b (x,y) (u,y) 0
/-- Lifted unstable arc.
Apply the inverse chart at the lifted height. -/
def arc (U : Box A) (x y u : ℝ) := U.b.symm ((u,y),arcTime U x y u)

/-- Height on a subinterval.
Use additivity of the signed height change. -/
theorem arc_time (hx : x ∈ ball (0:ℝ) U.r) (hy : y ∈ ball (0:ℝ) U.r)
    (hu : u ∈ ball (0:ℝ) U.r) (hv : v ∈ ball (0:ℝ) U.r) (ht : t ∈ Icc (0:ℝ) 1) :
    A.height U.b (u,y) (v,y) (arcTime U x y u) t = arcTime U x y ((v-u)*t+u) := by
  have hm : (v-u)*t+u ∈ ball (0:ℝ) U.r := by
    rw [show (v-u)*t+u = (1-t) • u + t • v by simp only [smul_eq_mul]; ring]
    exact convex_ball 0 U.r hu hv (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  let f := fun a => (A.coefficients U.b).P a y
  have he : (∫ s in (0:ℝ)..t, A.along U.b (u,y) (v,y) s) =
      ∫ a in u..((v-u)*t+u), f a := by
    have hh (s) : A.along U.b (u,y) (v,y) s = (v-u) * f ((v-u)*s+u) := by
      have hd : (v,y)-(u,y) = (v-u) • ((1,0) : ℝ × ℝ) := by ext <;> simp
      have hs : side (u,y) (v,y) s = ((v-u)*s+u,y) := by ext <;> simp [side] <;> ring
      rw [along,hs,hd,map_smul]
      rfl
    simp_rw [hh]
    rw [intervalIntegral.integral_const_mul]
    simpa only [smul_eq_mul,mul_zero,zero_add] using
      (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := t) f (v-u) u)
  have g := U.toWindow.heights.regular
  simp only [arcTime,advance,height,he,integral_x]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (g.horizontal x hx u hu y hy) (g.horizontal u hu _ hm y hy)]
  unfold f
  ring

/-- Agreement of parametrizations.
Read every point of a lifted subinterval on the original arc. -/
theorem arc_side (hx : x ∈ ball (0:ℝ) U.r) (hy : y ∈ ball (0:ℝ) U.r)
    (hu : u ∈ ball (0:ℝ) U.r) (hv : v ∈ ball (0:ℝ) U.r) (ht : t ∈ Icc (0:ℝ) 1) :
    U.b.symm (side (u,y) (v,y) t,A.height U.b (u,y) (v,y) (arcTime U x y u) t) =
      arc U x y ((v-u)*t+u) := by
  rw [arc_time hx hy hu hv ht,show side (u,y) (v,y) t = ((v-u)*t+u,y) by
    ext <;> simp [side] <;> ring]
  rfl

end Flows.Anosov.Relative

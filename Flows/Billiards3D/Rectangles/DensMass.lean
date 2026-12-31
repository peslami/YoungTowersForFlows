import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Flows.Billiards3D.Rectangles.DensEquals

/-! # DensMass -/

open MeasureTheory Set Filter Classical
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Density.Prefix.Family
variable {X Y K : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {H : X × Y → ℝ} {r : ℕ → ℝ}
    {P : Prefix X K} {n : ℕ} {x u : X} (F : P.Family μ ν H r)

variable [Countable K] [IsFiniteMeasure ν] (hr : ∀ n, 0 ≤ r n)
    (ht : Tendsto r atTop (𝓝 0)) (hH : Measurable H)
include hr ht hH

/-- Product. -/
theorem product : F.version =ᵐ[μ.prod ν] H :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (F.measurable hr ht hH) hH)).mpr
    (F.equals hr ht)

/-- Fix a future. Every approximating section has mass
one, and the limit has the same mass by dominated convergence. -/
theorem mass {C : ℝ} (hb : ∀ p, |H p| ≤ C)
    (hx : ∀ x, ∫ y, H (x,y) ∂ν = 1) (x : X) :
    ∫ y, F.version (x,y) ∂ν = 1 := by
  have hm (n : ℕ) : ∫ y, F.approx n (x,y) ∂ν = 1 := by
    refine (integral_congr_ae (g := fun y => H (F.point x n,y)) ?_).trans (hx _)
    filter_upwards [F.full] with y hy
    exact ite_eq_left hy
  have h := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n y => F.approx n (x,y)) (f := fun y => F.version (x,y)) (fun _ => C)
    (fun n => ((F.approx_measurable hH n).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (integrable_const _) (fun n => ?_)
    (Eventually.of_forall fun y => F.limit hr ht (x,y))
  · simp_rw [hm] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  filter_upwards [F.full] with y hy
  simpa only [Real.norm_eq_abs,approx,ite_eq_left hy] using hb (F.point x n,y)

end Flows.Billiards3D.Section.Density.Prefix.Family

import Flows.Billiards3D.Rotation.SweepExchange

/-! # The free flight volume identity for all nonnegative measurable tests -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
variable (F : Plane)


variable {τ : E2 → ℝ} {g : E2 → E2} (z : E2)
  {k : E2 → E2 → ℝ → ℝ≥0∞}

/-- Tilted free flight volume.
The time offset carries the negative sign. Spatial volume
and spherical area are both unnormalized. -/
theorem density_integral (ht : Measurable τ) (hg : Measurable g)
    (hk : Measurable (fun x : E2 × E2 × ℝ => k x.1 x.2.1 x.2.2))
    (hs : ∀ u a s, k u a s ≠ 0 → g u+a ∈ ball (0:E2) 1)
    {f : E3 → E3 → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    (∫⁻ p in {p | 0 < ⟪F.N,p⟫}, ∫⁻ q, density F τ g z k q p * f q p ∂volume ∂area) =
      ∫⁻ u, ∫⁻ a, ∫⁻ t, k u a t *
        f (front F τ g z a u-t • velocity F g a u) (velocity F g a u) := by
  let w := fun u a t => k u a t * f (front F τ g z a u-t • velocity F g a u) (velocity F g a u)
  have hw : Measurable (fun x : E2 × E2 × ℝ => w x.1 x.2.1 x.2.2) := by
    refine hk.mul (hf.comp (show Measurable (fun x : E2 × E2 × ℝ =>
      (front F τ g z x.2.1 x.1-x.2.2 • velocity F g x.2.1 x.1,velocity F g x.2.1 x.1)) from ?_))
    unfold front velocity slope lift altitude Plane.Q time
    fun_prop
  rw [tube F (f := fun q p => density F τ g z k q p * f q p)
    ((density_measurable F z ht hg hk).mul hf)]
  trans ∫⁻ v in ball (0:E2) 1, ∫⁻ s : ℝ, ∫⁻ u, w u (v-g u) (-time τ z (v-g u) u-s)
  · refine setLIntegral_congr_fun measurableSet_ball fun v hv => lintegral_congr fun s =>
      lintegral_congr fun u => ?_
    rw [density_line F z τ g k hv]
    simp only [w,front,velocity,slope,add_sub_cancel]
    congr 2
    module
  rw [exchange (f := fun v s u => w u (v-g u) (-time τ z (v-g u) u-s))
    (hw.comp (show Measurable (fun x : (E2 × E2) × ℝ =>
      (x.1.2,x.1.1-g x.1.2,-time τ z (x.1.1-g x.1.2) x.1.2-x.2)) from by unfold time; fun_prop))]
  exact lintegral_congr fun u => tilt_integral z (k := w) τ g u fun a s h =>
    hs u a s (left_ne_zero_of_mul h)

end Flows.Billiards3D.Front.Rotation

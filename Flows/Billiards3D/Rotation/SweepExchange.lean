import Flows.Billiards3D.Rotation.SweepInverse

/-! # Translation of the tilt and signed time variables -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
variable (F : Plane)


variable {τ : E2 → ℝ} {g : E2 → E2} (z : E2)
  {k : E2 → E2 → ℝ → ℝ≥0∞}

/-- Lifting a density through a line. -/
theorem density_line (τ : E2 → ℝ) (g : E2 → E2) (k : E2 → E2 → ℝ → ℝ≥0∞)
    {v : E2} (hv : v ∈ ball (0:E2) 1) (s : ℝ) (u : E2) :
    density F τ g z k (F.Q u+s • lift F v) (lift F v) =
      k u (v-g u) (-time τ z (v-g u) u-s) := by
  obtain ⟨hs,hu⟩ := invert F hv u s
  simp only [density,hs,hu,project_lift]
  congr 1
  ring

/-- Integrate first in signed time, then in tilt. -/
theorem tilt_integral (τ : E2 → ℝ) (g : E2 → E2) (u : E2)
    (hs : ∀ a s, k u a s ≠ 0 → g u+a ∈ ball (0:E2) 1) :
    (∫⁻ v in ball (0:E2) 1, ∫⁻ s, k u (v-g u) (-time τ z (v-g u) u-s)) =
      ∫⁻ a, ∫⁻ t, k u a t := by
  simp_rw [lintegral_sub_left_eq_self]
  rw [← lintegral_indicator measurableSet_ball,← lintegral_sub_right_eq_self
    (fun a => ∫⁻ t, k u a t) (g u)]
  apply lintegral_congr
  intro v
  by_cases hv : v ∈ ball (0:E2) 1
  · rw [indicator_of_mem hv]
  rw [indicator_of_notMem hv]
  symm
  have he : ∀ s, k u (v-g u) s = 0 := fun s => by
    by_contra h
    exact hv (by simpa using hs _ _ h)
  simp [he]

/-- Place the plane coordinate on the outside. -/
theorem exchange {f : E2 → ℝ → E2 → ℝ≥0∞}
    (hf : Measurable (fun x : (E2 × E2) × ℝ => f x.1.1 x.2 x.1.2)) :
    (∫⁻ v in ball (0:E2) 1, ∫⁻ s, ∫⁻ u, f v s u) =
      ∫⁻ u, ∫⁻ v in ball (0:E2) 1, ∫⁻ s, f v s u := by
  have hg : Measurable (Function.uncurry (fun v u => ∫⁻ s, f v s u)) :=
    hf.lintegral_prod_right'
  rw [← lintegral_lintegral_swap hg.aemeasurable]
  apply lintegral_congr
  intro v
  exact lintegral_lintegral_swap (f := f v) (hf.comp (show Measurable
    (fun x : ℝ × E2 => ((v,x.2),x.1)) by fun_prop)).aemeasurable

end Flows.Billiards3D.Front.Rotation

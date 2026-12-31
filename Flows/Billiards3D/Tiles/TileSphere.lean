import Flows.Billiards3D.Tiles.TileDisk

/-! # TileSphere -/

open Billiard3D Real MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Frame
variable (F : Frame) {r : ℝ}

/-- The positive part of the normal component
in the chosen frame. -/
def component (o : E3) (r : ℝ) (x : E3) :=
  ENNReal.ofReal ⟪F.v,r⁻¹ • (x-o)⟫

/-- Component measurable. -/
theorem component_measurable (o : E3) (r : ℝ) : Measurable (F.component o r) := by
  unfold component
  fun_prop

/-- The same formula on a translated sphere. -/
theorem sphere_integral :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ (o : E3) (r : ℝ), 0 < r →
      ∀ f : E3 → ℝ≥0∞, Measurable f →
      (∫⁻ x, f x * F.component o r x ∂sphereArea o r) =
        c * ∫⁻ u in ball (0:Plane) r, f (F.graph r u + o) := by
  obtain ⟨c,hc,hc',he⟩ := F.cap_integral
  refine ⟨c,hc,hc',fun o r hr f hf => ?_⟩
  rw [lintegral_sphereArea (g := fun x => f x * F.component o r x) (hf.mul (F.component_measurable o r))]
  have hh := he r hr (fun x => f (o+x)) (hf.comp (measurable_const.add measurable_id))
  simp only [component,outNormal hr]
  rw [hh]
  exact congrArg (c * ·) (lintegral_congr (fun x => congrArg f (add_comm _ _)))

end Flows.Billiards3D.Section.Frame

import Flows.Billiards3D.Tiles.TilePolar

/-! # TileDisk -/

open Billiard3D Real MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Frame
variable (F : Frame) {r : ℝ}

/-- Integrate over the outgoing hemisphere
with the cosine factor, using ordinary plane volume on the
transverse disk. The normalization is independent of radius. -/
theorem cap_integral :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ r : ℝ, 0 < r →
      ∀ f : E3 → ℝ≥0∞, Measurable f →
      ENNReal.ofReal (r ^ 2) * (∫⁻ n, f (r • n) * ENNReal.ofReal ⟪F.v,n⟫ ∂area) =
        c * ∫⁻ u in ball (0:Plane) r, f (F.graph r u) := by
  obtain ⟨c,hc,hc',he⟩ := F.factor
  refine ⟨c,hc,hc',fun r hr f hf => ?_⟩
  rw [← lintegral_cyl hr F.unit hf,he,Measure.restrict_smul,lintegral_smul_measure,
    F.axial_integral hr hf,smul_eq_mul]

end Flows.Billiards3D.Section.Frame

module

public import Flows.Anosov.Geometry.Distortion

/-! # The inverse time map in coordinates -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Normal
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {b d : Chart M} {x : Coordinates} {S T : Set Coordinates} {C t : ℝ}

/-- Inverse base map.
Return from target coordinates to the initial chart by negative elapsed time. -/
def backward (A : Flow M) (b d : Chart M) (t : ℝ) (x : Coordinates) :=
  b (A.act (-t) (d.symm x))

/-- Regularity of the inverse base map.
Compose the chart maps with the smooth inverse time map. -/
theorem backward_regular (A : Flow M) (hb : Smooth b) (hd : Smooth d)
    (hx : x ∈ d.target) (hp : A.act (-t) (d.symm x) ∈ b.source) :
    ContDiffAt ℝ 2 (backward A b d t) x := by
  have h₁ := hd.2.contMDiffAt (d.open_target.mem_nhds hx)
  have h₂ := A.spatial (-t) (d.symm x)
  have h₃ := hb.1.contMDiffAt (b.open_source.mem_nhds hp)
  exact ((h₃.comp x (h₂.comp x h₁)).contDiffAt).of_le (by decide)

/-- Differential in coordinates.
Use the chain rule for the two chart changes and the flow. -/
theorem backward_apply (A : Flow M) (hb : Smooth b) (hd : Smooth d)
    (hx : x ∈ d.target) (hp : A.act (-t) (d.symm x) ∈ b.source) (v : Coordinates) :
    fderiv ℝ (backward A b d t) x v =
      coords b (A.act (-t) (d.symm x))
        (A.push (-t) (d.symm x) (mfderiv Iᶜ I₃ d.symm x v)) := by
  have h₁ := (hd.2.contMDiffAt (d.open_target.mem_nhds hx)).mdifferentiableAt (by decide)
  have h₂ := (A.spatial (-t) (d.symm x)).mdifferentiableAt (by decide)
  have h₃ := (hb.1.contMDiffAt (b.open_source.mem_nhds hp)).mdifferentiableAt (by decide)
  have h := mfderiv_comp_apply x h₃ (h₂.comp x h₁) v
  erw [mfderiv_eq_fderiv,mfderiv_comp_apply x h₂ h₁] at h
  exact h

/-- Forward norm comparison.
Test the comparison estimate on the image of a tangent vector. -/
theorem Comparison.forward (hc : Comparison A b S C) (hb : Smooth b)
    (hp : p ∈ b.source) (hs : b p ∈ S) (v : TangentSpace I₃ p) :
    ‖NormedSpace.fromTangentSpace (b p) (coords b p v)‖ ≤ C * A.len p v := by
  have h := (hc _ hs (coords b p v)).2
  unfold length at h
  rw [hb.left hp,b.left_inv hp] at h
  exact h

/-- Inverse norm in coordinates.
Each change of chart contributes one comparison constant. -/
theorem backward_norm (A : Flow M) (hb : Smooth b) (hd : Smooth d)
    (hx : x ∈ d.target) (hp : A.act (-t) (d.symm x) ∈ b.source)
    (hC : 0 ≤ C) (hc : Comparison A b S C) (hc' : Comparison A d T C)
    (hs : backward A b d t x ∈ S) (ht : x ∈ T) :
    ‖fderiv ℝ (backward A b d t) x‖ ≤ (C)^2 * A.backNorm t (A.act (-t) (d.symm x)) := by
  let := A.metric
  let z := d.symm x
  let p := A.act (-t) z
  have hn := A.backNorm_nonneg t p
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _) hn) ?_
  intro v
  let w := mfderiv Iᶜ I₃ d.symm x v
  have hw : A.len p (A.push (-t) z w) ≤ A.backNorm t p * A.len z w := by
    have he : A.act t p = z := by unfold p; rw [A.add,add_neg_cancel,A.zero]
    unfold backNorm
    rw [he]
    exact (A.push (-t) z).le_opNorm w
  rw [backward_apply A hb hd hx hp]
  calc
    _ ≤ C * A.len p (A.push (-t) z w) := hc.forward hb hp hs _
    _ ≤ C * (A.backNorm t p * (C * ‖v‖)) := mul_le_mul_of_nonneg_left
      (hw.trans (mul_le_mul_of_nonneg_left (hc' _ ht v).1 hn)) hC
    _ = (C)^2 * A.backNorm t p * ‖v‖ := by ring

end Flows.Anosov.Flow.Normal

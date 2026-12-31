module

public import Flows.Anosov.Orientation.OrientationDefinition

/-! # Determinant signs on overlapping charts -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Orientation
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [IsManifold I₃ 1 M] {w x y z : M}

/-- Sign convention.
Use positive sign exactly on the positive half-line. -/
def sign (r : ℝ) := if 0 < r then (1:ℝ) else -1

/-- Absolute value of a sign.
Both choices have unit absolute value. -/
theorem sign_abs (r : ℝ) : |sign r| = 1 := by
  unfold sign
  split <;> simp

/-- Multiplication of signs.
Separate the sign cases of the two nonzero factors. -/
theorem sign_mul {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    sign (r*s) = sign r * sign s := by
  unfold sign
  rcases hr.lt_or_gt with h|h <;> rcases hs.lt_or_gt with k|k
  · simp [h.not_gt,k.not_gt,mul_pos_of_neg_of_neg h k]
  · simp [h.not_gt,k,(mul_neg_of_neg_of_pos h k).not_gt]
  · simp [h,k.not_gt,(mul_neg_of_pos_of_neg h k).not_gt]
  simp [h,k,mul_pos h k]

/-- Jacobian of a chart change.
Take the determinant of the tangent coordinate change. -/
def jac (x y z : M) := (tangentCoordChange I₃ x y z).det

/-- Transition sign.
Read the sign of the Jacobian. -/
def change (x y z : M) := sign (jac x y z)

/-- Derivative formula.
Express the Jacobian using the Euclidean chart derivative. -/
theorem jac_formula (x y z : M) : jac x y z =
    (fderiv ℝ ((chartAt Space y) ∘ (chartAt Space x).symm) (chartAt Space x z)).det := by
  rw [jac,tangentCoordChange_def,show range (I₃ : Space → Space) = univ from range_id,
    fderivWithin_univ]
  rfl

omit [IsManifold I₃ 1 M] in
/-- Membership in the extended chart.
Pass to the extended coordinates. -/
theorem src (hx : z ∈ (chartAt Space x).source) : z ∈ (extChartAt I₃ x).source := by
  rwa [extChartAt_source]

/-- Identity determinant.
Use the tangent change from a chart to itself. -/
theorem jac_refl (hx : z ∈ (chartAt Space x).source) : jac x x z = 1 := by
  have he : tangentCoordChange I₃ x x z = ContinuousLinearMap.id ℝ Space :=
    ContinuousLinearMap.ext fun _ => tangentCoordChange_self (src hx)
  rw [jac,he]
  exact LinearMap.det_id

/-- Chain rule for determinants.
Apply multiplicativity to two tangent coordinate changes. -/
theorem jac_comp (hw : z ∈ (chartAt Space w).source) (hx : z ∈ (chartAt Space x).source)
    (hy : z ∈ (chartAt Space y).source) :
    jac w y z = jac w x z * jac x y z := by
  have he : tangentCoordChange I₃ w y z =
      (tangentCoordChange I₃ x y z).comp (tangentCoordChange I₃ w x z) :=
    ContinuousLinearMap.ext fun _ =>
      (tangentCoordChange_comp ⟨⟨src hw,src hx⟩,src hy⟩).symm
  rw [jac,he,mul_comm]
  exact LinearMap.det_comp _ _

/-- Nonzero Jacobian.
Use the inverse chart change. -/
theorem nonzero (hx : z ∈ (chartAt Space x).source) (hy : z ∈ (chartAt Space y).source) :
    jac x y z ≠ 0 := by
  intro h
  have he := jac_comp hx hy hx
  rw [jac_refl hx,h,zero_mul] at he
  exact one_ne_zero he

/-- Identity transition sign.
Apply the sign convention to the identity determinant. -/
theorem change_refl (hx : z ∈ (chartAt Space x).source) : change x x z = 1 := by
  simp [change,jac_refl hx,sign]

/-- Composition of signs.
Combine multiplicativity and nonvanishing. -/
theorem change_comp (hw : z ∈ (chartAt Space w).source) (hx : z ∈ (chartAt Space x).source)
    (hy : z ∈ (chartAt Space y).source) :
    change w y z = change w x z * change x y z := by
  rw [change,jac_comp hw hx hy]
  exact sign_mul (nonzero hw hx) (nonzero hx hy)

/-- Local constancy of signs.
Use continuity of the nonzero determinant on the overlap. -/
theorem locally (hx : z ∈ (chartAt Space x).source) (hy : z ∈ (chartAt Space y).source) :
    ∀ᶠ u in 𝓝 z, change x y u = change x y z := by
  have hs := inter_mem ((chartAt Space x).open_source.mem_nhds hx)
    ((chartAt Space y).open_source.mem_nhds hy)
  have hc : ContinuousAt (jac x y) z :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((continuousOn_tangentCoordChange (I := I₃) x y).continuousAt
        (by rwa [extChartAt_source,extChartAt_source]))
  rcases (nonzero hx hy).lt_or_gt with h|h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with u hu
    simp [change,sign,hu.not_gt,h.not_gt]
  filter_upwards [hc.eventually (lt_mem_nhds h)] with u hu
  simp [change,sign,hu,h]

end Flows.Anosov.Orientation

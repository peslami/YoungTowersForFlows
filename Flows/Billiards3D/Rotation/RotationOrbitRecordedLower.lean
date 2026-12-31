import Flows.Billiards3D.Rotation.RotationOrbitRecordedPoint

/-! # Lower incidence bounds throughout the retained history -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a u : E2} {r d L h : ℝ}
open Angular.Jacobian
local notation "X" => E3 × E3
variable {n : ℕ} {x : X} {s t c σ δ e θ : ℝ}
variable (ha : T.Adm P) (hp : ‖velocity F g a u‖ = 1)
    (hc : Clear T P (front F τ g z a u,velocity F g a u)) (ht : |time τ z a u| ≤ P.sf)
include ha hp hc ht

/-- Least recorded cosine up to the next impact.
The segment may end after the last section as long as it ends
strictly before the next collision. The free segment records one. -/
theorem recorded_lower (hd : 0 < δ) (he : 0 < e) (hw : θ ∈ Ioo (0:ℝ) 1)
    (hk : width δ e θ n ≤ (P.κ⁻¹)^2)
    (hcut : ∀ j < n, globalCut T P (width δ e θ j) (state T P F τ g z a u j) ≠ 0)
    (htime : t < arrivalAt T P F τ g z a u n + T.tau1 (state T P F τ g z a u n))
    (hr : Recorded T P (front F τ g z a u,velocity F g a u) t c) :
    P.κ * Real.sqrt (width δ e θ n) ≤ c := by
  have hz : |(0:ℝ)| ≤ P.sf := by simpa using P.sf_pos.le
  have hx : (front F τ g z a u,velocity F g a u) ∈ T.Omega := by simpa using hc.omega hp hz
  rw [(next_impact ha hp hc ht n).2] at htime
  rcases record_index ha hx htime hr with rfl|⟨j,hj,rfl⟩
  · have hm := (Real.sqrt_le_sqrt hk).trans (Real.sqrt_sq (inv_nonneg.mpr P.κ_pos.le)).le
    exact (mul_le_mul_of_nonneg_left hm P.κ_pos.le).trans_eq (mul_inv_cancel₀ P.κ_pos.ne')
  rw [← (next_impact ha hp hc ht j).1]
  have hm : width δ e θ n ≤ width δ e θ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw.1.le hw.2.le hj.le)
      (Real.sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) P.κ_pos.le).trans
    (guard_cosine ha (state_omega ha hp hc ht j) (width_pos hd he hw.1 j) (hcut j hj))

/-- Recorded incidence through the section.
A single initial restriction on the widths suffices for all indices. -/
theorem recorded_at_section (hd : 0 < δ) (he : 0 < e) (hw : θ ∈ Ioo (0:ℝ) 1)
    (hk : width δ e θ 0 ≤ (P.κ⁻¹)^2)
    (hcut : ∀ j < n, globalCut T P (width δ e θ j) (state T P F τ g z a u j) ≠ 0)
    (htime : t ≤ arrivalAt T P F τ g z a u n)
    (hr : Recorded T P (front F τ g z a u,velocity F g a u) t c) :
    P.κ * Real.sqrt (width δ e θ n) ≤ c :=
  recorded_lower ha hp hc ht hd he hw ((width_le hd he hw n).1.trans hk) hcut
    (htime.trans_lt (lt_add_of_pos_right _ (tau1_pos
      (ha.const.flight _ (state_omega ha hp hc ht n)).1))) hr

end Flows.Billiards3D.Front.Rotation

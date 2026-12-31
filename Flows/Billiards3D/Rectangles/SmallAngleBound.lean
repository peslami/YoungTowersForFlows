import Flows.Billiards3D.Rectangles.SmallAngles

/-! # SmallAngleBound -/

open Billiard3D Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Curvature
variable {T : Table} {C H L : ℝ} {d : Control T}

namespace Angles
variable {F : PairFrame} {z : Orbit T} (h : Angles F z)

/-- Both changes together have norm at most
three. Only the inverse position change uses the lower
bound for the collision cosine. -/
theorem upper (p : Coordinates) : ‖h.change p‖ ≤ 3*‖p‖ := by
  unfold change
  rw [LinearEquiv.prodCongr_apply]
  refine max_le ?_ ?_
  · refine (Frame.change_bound _ _ _ _ (z.normal_unit 0) h.q_bound _).trans ?_
    norm_num
    exact norm_fst_le p
  refine (Frame.change_bound _ _ _ _ (z.v_unit 0) h.v_bound _).trans ?_
  norm_num
  exact norm_snd_le p

/-- Inverse. -/
theorem inverse (hc : (z.cosine 0)⁻¹ ≤ H) (p : Coordinates) :
    ‖h.change.symm p‖ ≤ (1+H)*‖p‖ := by
  have hn := ((one_le_inv₀ (z.cosine_pos 0)).mpr (z.cosine_le_one _)).trans hc
  have hq : |⟪z.normal 0,(axis z).v⟫|⁻¹ ≤ H := by
    rwa [angle,abs_of_pos (z.cosine_pos _)]
  have hv : |⟪z.v 0,(axis z).v⟫|⁻¹ ≤ H := by rwa [unit,abs_one,inv_one]
  unfold change
  rw [LinearEquiv.prodCongr_symm,LinearEquiv.prodCongr_apply]
  refine max_le ?_ ?_
  · exact (Frame.change_inverse _ _ _ _ (z.normal_unit 0) hq _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le p) (by linarith))
  exact (Frame.change_inverse _ _ _ _ (z.v_unit 0) hv _).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le p) (by linarith))

end Angles

end Flows.Billiards3D.Section

import Flows.Billiards3D.Rectangles.SmallCompressed

/-! # SmallSplit -/

open Billiard3D Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Curvature
variable {T : Table} {C H L : ℝ} {d : Control T}

/-- The unstable component and the stable
component multiplied by the difference of curvatures. -/
structure Split where
  U : Plane →ₗ[ℝ] Plane
  D : Plane ≃ₗ[ℝ] Plane

namespace Split

variable (A : Split)

/-- Second. -/
def second (p : Coordinates) := A.U p.1 - p.2
/-- First. -/
def first (p : Coordinates) := p.1 - A.D.symm (A.second p)

/-- Transform. -/
def transform : Coordinates ≃ₗ[ℝ] Coordinates where
  toFun p := (A.first p,A.second p)
  invFun p := (p.1 + A.D.symm p.2,A.U (p.1 + A.D.symm p.2) - p.2)
  map_add' p q := by
    ext1 <;> simp only [first,second,Prod.fst_add,Prod.snd_add,map_add,map_sub] <;> abel
  map_smul' r p := by
    ext1 <;> simp only [first,second,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,
      map_smul,smul_sub,map_sub]
  left_inv p := by
    simp only [first,second,sub_add_cancel,sub_sub_cancel,Prod.mk.eta]
  right_inv p := by
    simp only [first,second,sub_sub_cancel,add_sub_cancel_right,Prod.mk.eta]

/-- Bounds for the two components and their
inverse need only an upper bound on the unstable curvature
and an upper bound on the inverse difference. -/
theorem controlled (hC : 1 ≤ C)
    (hu : ∀ x, ‖A.U x‖ ≤ C * ‖x‖) (hd : ∀ x, ‖A.D.symm x‖ ≤ C * ‖x‖)
    (p : Coordinates) :
    ‖A.transform p‖ ≤ (1+C*(1+C))*‖p‖ ∧ ‖p‖ ≤ (1+C*(1+C))*‖A.transform p‖ := by
  have hpos := zero_le_one.trans hC
  have b (x y : Plane) (r : ℝ) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
      (f : Plane → Plane) (hf : ∀ v, ‖f v‖ ≤ C*‖v‖) :
      ‖x - f y‖ ≤ (1+C)*r ∧ ‖x + f y‖ ≤ (1+C)*r := by
    have he := add_le_add hx ((hf y).trans (mul_le_mul_of_nonneg_left hy hpos))
    rw [add_mul,one_mul]
    exact ⟨(norm_sub_le _ _).trans he,(norm_add_le _ _).trans he⟩
  have h (x y : Plane) (r : ℝ) (hr : 0 ≤ r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ (1+C)*r)
      (f : Plane → Plane) (hf : ∀ v, ‖f v‖ ≤ C*‖v‖) :
      ‖x - f y‖ ≤ (1+C*(1+C))*r ∧ ‖y‖ ≤ (1+C*(1+C))*r := by
    have he := add_le_add hx ((hf y).trans (mul_le_mul_of_nonneg_left hy hpos))
    constructor
    · rw [add_mul,one_mul,mul_assoc]
      exact (norm_sub_le _ _).trans he
    exact hy.trans (mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg C]) hr)
  have hy : ‖A.second p‖ ≤ (1+C)*‖p‖ := by
    rw [second,norm_sub_rev]
    exact (b _ _ _ (norm_snd_le p) (norm_fst_le p) _ hu).1
  constructor
  · exact max_le_iff.mpr (h _ _ _ (norm_nonneg p) (norm_fst_le p) hy _ hd)
  have hx := (b _ _ _ (norm_fst_le (A.transform p))
    (norm_snd_le (A.transform p)) _ hd).2
  change ‖p.1 - A.D.symm (A.second p) + A.D.symm (A.second p)‖ ≤ _ at hx
  rw [sub_add_cancel] at hx
  obtain ⟨h₂,h₁⟩ := h _ _ _ (norm_nonneg _) (norm_snd_le (A.transform p)) hx _ hu
  change ‖A.U p.1 - p.2 - A.U p.1‖ ≤ _ at h₂
  rw [sub_right_comm,sub_self,zero_sub,norm_neg] at h₂
  exact max_le h₁ h₂

end Split

end Flows.Billiards3D.Section

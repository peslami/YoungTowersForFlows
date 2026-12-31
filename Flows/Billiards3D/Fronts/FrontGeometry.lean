import Flows.Billiards3D.Fronts.FrontGrowth

/-! # Uniform geometry back to the previous collision -/

open Billiard3D Billiard3D.Table MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Front
variable {T : Table} {P : Params} {ℓ : StdPair} {x y : E3 × E3} {u v : E2}

/-- Previous outgoing state.
From a point of the shifted collision section undo the free flight. -/
def previous (P : Params) (x : E3 × E3) := (x.1 - P.sf • x.2,x.2)

/-- The previous collision is transverse.
The front point belongs to the same unbroken free flight. -/
theorem previous_mem (ha : T.Adm P) (h : T.IsPair P ℓ) (hu : u ∈ ℓ.D) :
    let z := previous P (T.xf P.sf ℓ.toStdGraph u)
    z ∈ T.MPos ∧ ℓ.phase u = flow0 (T.back (ℓ.phase u)) z ∧
      ¬ T.ColBy z (T.back (ℓ.phase u)) := by
  obtain ⟨w,hw,he,hf,hn,_⟩ := (h.hasPast ha).base hu
  have ht : previous P (T.xf P.sf ℓ.toStdGraph u) = w := by
    rw [he]
    exact Prod.ext (add_sub_cancel_right _ _) rfl
  simp only [ht]
  exact ⟨hw,hf,hn⟩

/-- Previous collision positions. -/
theorem previous_lip (P : Params) (x y : E3 × E3) :
    ‖(previous P x).1 - (previous P y).1‖ ≤ (1+P.sf)*‖x-y‖ := by
  have he : (previous P x).1 - (previous P y).1 =
      (x.1-y.1)-P.sf • (x.2-y.2) := by
    simp only [previous,smul_sub]
    abel
  rw [he,add_mul,one_mul]
  refine (norm_sub_le _ _).trans (add_le_add (norm_fst_le (x-y)) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos P.sf_pos]
  exact mul_le_mul_of_nonneg_left (norm_snd_le (x-y)) P.sf_pos.le

/-- Coefficient for the boundary normals. -/
def normalCost (T : Table) (P : Params) := max T.rmin⁻¹ (2 / P.τmin)

/-- Normals on all lifted obstacles.
The same obstacle gives the inverse radius estimate. Distinct
obstacles are separated by the lower free flight bound. -/
theorem normal_lip (ha : T.Adm P) (hx : x ∈ T.MPos) (hy : y ∈ T.MPos) :
    ‖T.nrm x.1 - T.nrm y.1‖ ≤ normalCost T P * ‖x.1-y.1‖ := by
  obtain ⟨_,i,z,hx,_⟩ := hx
  obtain ⟨_,j,w,hy,_⟩ := hy
  by_cases he : (i,z) = (j,w)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [nrm_eq hx,nrm_eq hy,← smul_sub,sub_sub_sub_cancel_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (T.radius_pos i))]
    exact mul_le_mul_of_nonneg_right ((inv_anti₀ T.rmin_pos (T.rmin_le i)).trans
      (le_max_left _ _)) (norm_nonneg _)
  have hsep := ha.const.sep.far hx he
  have ht : P.τmin ≤ ‖x.1-y.1‖ := by
    linarith only [hsep,hy,norm_sub_le_norm_sub_add_norm_sub x.1 y.1 (T.ctr j w)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_nrm hx,norm_nrm hy,one_add_one_eq_two]
  exact ((div_mul_cancel₀ 2 P.τmin_pos.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left ht (div_nonneg (by norm_num) P.τmin_pos.le))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Difference of outgoing cosines. -/
theorem cosine_lip (hx : x ∈ T.MPos) (hy : y ∈ T.MPos) :
    |⟪x.2,T.nrm x.1⟫ - ⟪y.2,T.nrm y.1⟫| ≤ ‖x.2-y.2‖ + ‖T.nrm x.1-T.nrm y.1‖ := by
  obtain ⟨_,_,he,_⟩ := hx.2
  have h₁ := abs_real_inner_le_norm (x.2-y.2) (T.nrm x.1)
  have h₂ := abs_real_inner_le_norm y.2 (T.nrm x.1-T.nrm y.1)
  rw [inner_sub_left,norm_nrm he,mul_one] at h₁
  rw [inner_sub_right,hy.1,one_mul] at h₂
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

/-- For Lemma 22.3. Curvature between two positive multiples of the identity.
The lower bound is on the perpendicular plane only. -/
theorem curvature (h : P.IsGenStdPair ℓ) (hu : u ∈ ℓ.D) (w : E3)
    (hw : ⟪w,ℓ.vel u⟫ = 0) :
    ⟪w,ℓ.B u w⟫ ∈ Icc (P.a*‖w‖^2) (P.b⁻¹*‖w‖^2) := by
  refine ⟨h.graph.a_le_B_perp hu hw,?_⟩
  exact ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (h.graph.norm_B_apply_le P.a_pos.le hu w)
      (norm_nonneg _))).trans_eq (by ring)

end Flows.Billiards3D.Front

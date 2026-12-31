import Flows.Billiards3D.Rotation.RotationDisk

/-! # Uniform free flight under rotations, including near grazing -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {T : Table} {P : Params} {h t s : ℝ} {q p : E3}
  {i : Fin T.k} {z : Fin 3 → ℤ}

/-- Uniform distance gained on the preceding sphere. -/
theorem departure (T : Table) (hh : 0 < h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i (q p : E3), ‖q‖ = T.radius i → ‖p‖ = 1 →
      0 ≤ ⟪q,p⟫ → ∀ t : ℝ, h ≤ t → T.radius i + ε ≤ ‖q+t • p‖ := by
  obtain ⟨R,hR⟩ := (Set.finite_range T.radius).bddAbove
  let a := max R 0
  have ha : 0 ≤ a := le_max_right _ _
  let ε := Real.sqrt (a^2+h^2)-a
  have he : 0 < ε := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by nlinarith))
  refine ⟨ε,he,?_⟩
  intro i q p hq hp hd t ht
  have hs := norm_add_sq_real q (t • p)
  rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,hp,mul_one,sq_abs,hq] at hs
  have heq : (a+ε)^2 = a^2+h^2 := by
    rw [show a+ε = Real.sqrt (a^2+h^2) by unfold ε; ring,Real.sq_sqrt (by positivity)]
  have hr : T.radius i ≤ a := (hR (Set.mem_range_self i)).trans (le_max_left _ _)
  have hg : 0 < t := hh.trans_le ht
  nlinarith [mul_nonneg hg.le hd,mul_le_mul_of_nonneg_right hr he.le,
    norm_nonneg (q+t • p),T.radius_pos i]

/-- Clearance from every lifted ball.
The last contact may be tangent. Time is measured from that contact. -/
theorem clearance (ha : T.Adm P) (hh : 0 < h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (i : Fin T.k) (z : Fin 3 → ℤ) (q p : E3),
      ‖q-T.ctr i z‖ = T.radius i → ‖p‖ = 1 → 0 ≤ ⟪q-T.ctr i z,p⟫ →
      ∀ t : ℝ, t ∈ Icc h (7*P.sf/2) → ∀ j w,
        T.radius j + ε ≤ ‖q+t • p-T.ctr j w‖ := by
  obtain ⟨ε,he,hd⟩ := departure T hh
  have hf := P.sf_pos
  refine ⟨min ε (P.sf/2),by positivity,?_⟩
  intro i z q p hq hp hm t ht j w
  by_cases hij : (i,z) = (j,w)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hij
    rw [add_sub_right_comm]
    exact (add_le_add_right (min_le_left _ _) _).trans (hd i _ _ hq hp hm _ ht.1)
  have hu := ha.const.sep.far hq hij
  have h1 := norm_sub_le_norm_sub_add_norm_sub q (q+t • p) (T.ctr j w)
  rw [norm_sub_rev q (q+t • p),add_sub_cancel_left,norm_smul,hp,mul_one,Real.norm_eq_abs,
    abs_of_pos (hh.trans_le ht.1)] at h1
  linarith only [hu,h1,ht.2,min_le_right ε (P.sf/2),
    show P.τmin = 4*P.sf by unfold TableConst.sf; ring]

/-- Stability of the entire free interval.
Advance the original contact by a time between the shifted section
plus the fixed advance and three halves of the section time. -/
theorem clear_near (ha : T.Adm P) (hh : 0 < h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (i : Fin T.k) (z : Fin 3 → ℤ) (q p : E3),
      ‖q-T.ctr i z‖ = T.radius i → ‖p‖ = 1 → 0 ≤ ⟪q-T.ctr i z,p⟫ →
      ∀ t : ℝ, t ∈ Icc (P.sf+h) (3*P.sf/2) → ∀ Q v : E3,
      ‖Q-(q+t • p)‖ + 2*P.sf*‖v-p‖ ≤ ε →
      ∀ s ∈ Icc (-P.sf) (2*P.sf), ∀ j w, T.radius j + ε ≤ ‖Q+s • v-T.ctr j w‖ := by
  obtain ⟨ε,he,hd⟩ := clearance ha hh
  refine ⟨ε/2,half_pos he,?_⟩
  intro i z q p hq hp hm t ht Q v hv s hs j w
  have h₁ := hd i z q p hq hp hm (t+s) ⟨by linarith [ht.1,hs.1],by linarith [ht.2,hs.2]⟩ j w
  have h₂ : ‖Q+s • v-(q+(t+s) • p)‖ ≤ ε/2 := by
    rw [show Q+s • v-(q+(t+s) • p) = Q-(q+t • p)+s • (v-p) by module]
    refine (norm_add_le _ _).trans (le_trans ?_ hv)
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨by linarith [hs.1,P.sf_pos],hs.2⟩) (norm_nonneg _))
  rw [norm_sub_rev] at h₂
  linarith only [h₁,h₂,norm_sub_le_norm_sub_add_norm_sub (q+(t+s) • p) (Q+s • v) (T.ctr j w)]

end Flows.Billiards3D.Front.Rotation

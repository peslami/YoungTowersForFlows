import Flows.Billiards3D.Geometry.Variation

/-! # Projections perpendicular to the current flight -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

/-- The transverse projection at a unit velocity. -/
def transverse (v x : E3) := x - ⟪v,x⟫ • v

namespace transverse

variable {v u : E3} (x : E3)

/-- Add. -/
theorem add (v y : E3) : transverse v (x+y) = transverse v x + transverse v y := by
  unfold transverse
  rw [inner_add_right,add_smul]
  abel

/-- Sub. -/
theorem sub (v y : E3) : transverse v (x-y) = transverse v x - transverse v y := by
  unfold transverse
  rw [inner_sub_right,sub_smul]
  abel

/-- Smul. -/
theorem smul (v : E3) (a : ℝ) : transverse v (a • x) = a • transverse v x := by
  unfold transverse
  rw [real_inner_smul_right,mul_smul,smul_sub]

/-- Self. -/
theorem self (hv : ‖v‖ = 1) : transverse v v = 0 := by
  rw [transverse,real_inner_self_eq_norm_sq,hv,one_pow,one_smul,sub_self]

/-- Norm and change of projection. -/
theorem norm_le (hv : ‖v‖ = 1) : ‖transverse v x‖ ≤ ‖x‖ := by
  suffices h : ‖transverse v x‖^2 ≤ ‖x‖^2 by
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  rw [transverse,norm_sub_sq_real,real_inner_smul_right,norm_smul,hv,
    Real.norm_eq_abs,mul_one,sq_abs,real_inner_comm v x]
  nlinarith [sq_nonneg ⟪v,x⟫]

/-- Change. -/
theorem change (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) :
    ‖transverse v x - transverse u x‖ ≤ 2 * ‖u-v‖ * ‖x‖ := by
  have he : transverse v x - transverse u x =
      ⟪u,x⟫ • (u-v) + ⟪u-v,x⟫ • v := by
    unfold transverse
    rw [inner_sub_left,smul_sub,sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,hv,mul_one,Real.norm_eq_abs,Real.norm_eq_abs]
  have hh := abs_real_inner_le_norm u x
  rw [hu,one_mul] at hh
  have ht := mul_le_mul_of_nonneg_right hh (norm_nonneg (u-v))
  linarith only [ht,abs_real_inner_le_norm (u-v) x]

/-- Recovering the inner product with a velocity difference. -/
theorem pairing (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) :
    |⟪x,u-v⟫| ≤ ‖transverse v x‖ * ‖u-v‖ + ‖x‖ * ‖u-v‖^2 / 2 := by
  have he : ⟪v,u-v⟫ = -(‖u-v‖^2 / 2) := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,hv,hu,real_inner_comm v u]
    ring
  have hw : ⟪x,u-v⟫ = ⟪transverse v x,u-v⟫ + ⟪v,x⟫ * (-(‖u-v‖^2/2)) := by
    rw [transverse,inner_sub_left,real_inner_smul_left,he,sub_add_cancel]
  rw [hw]
  refine (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) ?_)
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ ‖u-v‖^2/2),← mul_div_assoc]
  have ht := abs_real_inner_le_norm v x
  rw [hv,one_mul] at ht
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) (by norm_num)

end transverse

variable {T : Table} {w u : Orbit T} {i : ℤ} {A : Set ℤ}

/-- Turning. -/
theorem Orbit.turning (w : Orbit T) (i : ℤ) : ‖w.v (i+1) - w.v i‖ = 2*w.cosine (i+1) := by
  rw [w.reflection i,add_sub_cancel_left,norm_smul,w.normal_unit,mul_one,Real.norm_eq_abs]
  exact abs_of_pos (mul_pos (by norm_num) (w.cosine_pos _))

/-- Transport of a transverse displacement. -/
theorem Agree.transverse_step (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A) :
    ‖transverse (w.v i) (dq w u i)‖ ≤
      ‖transverse (w.v (i+1)) (dq w u (i+1))‖ + u.length i * ‖dv w u i‖ +
      4*w.cosine (i+1)*‖dq w u (i+1)‖ := by
  have he : transverse (w.v i) (dq w u (i+1)) =
      transverse (w.v i) (dq w u i) + u.length i • transverse (w.v i) (dv w u i) := by
    rw [h.flight hi hj,transverse.add,transverse.sub,transverse.smul,transverse.smul,
      dv,transverse.sub,transverse.self (w.v_unit i),smul_zero,sub_zero,sub_zero]
  have hh := transverse.change (dq w u (i+1)) (w.v_unit i) (w.v_unit (i+1))
  rw [w.turning] at hh
  have hs := (norm_le_norm_sub_add _ _).trans (add_le_add_left hh _)
  have ht := norm_sub_le (transverse (w.v i) (dq w u (i+1)))
    (u.length i • transverse (w.v i) (dv w u i))
  rw [he,add_sub_cancel_right,← he,norm_smul,Real.norm_eq_abs,abs_of_pos (u.length_pos i)] at ht
  have hu := mul_le_mul_of_nonneg_left (transverse.norm_le (dv w u i) (w.v_unit i))
    (u.length_pos i).le
  linarith only [hu,hs,ht]

end Flows.Billiards3D.Section
end

/- Uniform constants for the table. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section

/-- Bounds on all flights, radii and blocks of a fixed table. -/
structure Control (T : Table) where
  δ : ℝ
  L : ℝ
  R : ℝ
  c : ℝ
  K : ℕ
  gap : T.GapBound δ
  upper_pos : 0 < L
  radius_pos : 0 < R
  incidence_pos : 0 < c
  one : 1 ≤ K
  upper : ∀ w : Orbit T, ∀ i, w.length i ≤ L
  radius : ∀ j, T.radius j ≤ R
  hit : ∀ (w : Orbit T) (i : ℤ), ∃ j, i < j ∧ j ≤ i+K ∧ c ≤ w.cosine j

namespace Control
variable {T : Table}

/-- Exists of incidence. -/
theorem exists_of_incidence (hT : T.FiniteHorizon) (hc : Orbit.Incidence T) :
    Nonempty (Control T) := by
  obtain ⟨δ,hδ⟩ := T.exists_gapBound hT
  obtain ⟨L,hL⟩ := T.exists_tau1_le hT
  obtain ⟨R,hr,hR⟩ := radius_bound T
  obtain ⟨K,hK,c,hc',hp⟩ := hc
  refine ⟨⟨δ,|L|+1,R,c,K,hδ,by positivity,hr,hc',hK,?_,hR,hp⟩⟩
  intro w i
  exact ((hL _ (Table.M_subset_Omega (Table.MPos_subset_M (w.outgoing i)))).2).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

variable (d : Control T) {w u : Orbit T} {i j : ℤ} {A : Set ℤ}

/-- Lower. -/
theorem lower (w : Orbit T) (i : ℤ) : d.δ ≤ w.length i :=
  d.gap.le_tau1 (w.outgoing i) (w.hit i)

/-- Flight and reflection errors on one step. -/
theorem step (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A) :
    ‖dv w u i‖^2 ≤ d.δ⁻¹ * (D w u i - D w u (i+1)) ∧
    (w.cosine (i+1) + u.cosine (i+1)) * ‖dq w u (i+1)‖^2 ≤
      d.R * (D w u i - D w u (i+1)) := by
  obtain ⟨h₁,h₂⟩ := h.losses hi hj
  constructor
  · rw [← div_eq_inv_mul]
    refine (le_div_iff₀' d.gap.1).mpr ((mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans h₁)
    linarith only [d.lower w i,d.lower u i]
  rw [div_mul_eq_mul_div] at h₂
  exact ((div_le_iff₀' (w.radius_pos _)).mp h₂).trans
    (mul_le_mul_of_nonneg_right (d.radius _) (sub_nonneg.mpr (h.decreasing hi hj)))

end Control
end Flows.Billiards3D.Section
end

/- Transverse control over a block ending with a definite incidence. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section

/-- Iteration of the squared projection estimate. -/
theorem block_iterate (f : ℤ → ℝ) {i j : ℤ} {B : ℝ} (hij : i ≤ j)
    (hb : 0 ≤ B) (he : f j ≤ B)
    (hs : ∀ k ∈ Ico i j, f k ≤ 3*f (k+1) + B) :
    f i ≤ 4^(j-i).toNat * B := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, i = j-n := ⟨(j-i).toNat,by omega⟩
  subst i
  rw [sub_sub_cancel,Int.toNat_natCast]
  induction n with
  | zero => simpa
  | succ n ih =>
    have hp : 1 ≤ (4:ℝ)^n := one_le_pow₀ (by norm_num)
    have hd := hs (j-↑(n+1:ℕ)) (by simp only [mem_Ico]; omega)
    rw [show j-↑(n+1:ℕ)+1 = j-n by omega] at hd
    have ht := ih (by omega) (fun k hk => hs k (by simp only [mem_Ico] at *; omega))
    rw [pow_succ]
    linarith only [hd,ht,mul_le_mul_of_nonneg_right hp hb]

variable {T : Table} {w u : Orbit T} {i j : ℤ} {A : Set ℤ}

/-- Transversesq. -/
def transverseSq (w u : Orbit T) (i : ℤ) := ‖transverse (w.v i) (dq w u i)‖^2

namespace Control
variable (d : Control T)

/-- Base. -/
def base := 3 * (d.L^2*d.δ⁻¹ + 16*d.R) + d.R/d.c

/-- Base pos. -/
theorem base_pos : 0 < d.base := by
  have := d.gap.1
  have := d.radius_pos
  have := d.incidence_pos
  unfold base
  positivity

/-- A lower bound on the incidence controls the displacement. -/
theorem contact (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A)
    (hc : d.c ≤ w.cosine (i+1)) :
    transverseSq w u (i+1) ≤ d.base * (D w u i - D w u (i+1)) := by
  have hv := (d.step h hi hj).2
  have hs : d.c * ‖dq w u (i+1)‖^2 ≤ d.R * (D w u i - D w u (i+1)) :=
    (mul_le_mul_of_nonneg_right (hc.trans (le_add_of_nonneg_right
      (u.cosine_pos (i+1)).le)) (sq_nonneg _)).trans hv
  unfold transverseSq
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (transverse.norm_le _ (w.v_unit _)) 2)
  apply le_trans ((le_div_iff₀' d.incidence_pos).mpr hs)
  rw [mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (h.decreasing hi hj))
  have := d.gap.1
  have := d.radius_pos
  exact le_add_of_nonneg_left (by positivity)

/-- One step of the squared projection estimate. -/
theorem projected (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A) :
    transverseSq w u i ≤ 3*transverseSq w u (i+1) + d.base * (D w u i - D w u (i+1)) := by
  let r := D w u i - D w u (i+1)
  have hr : 0 ≤ r := sub_nonneg.mpr (h.decreasing hi hj)
  have hL := u.length_pos i
  have hC := w.cosine_pos (i+1)
  obtain ⟨hv,hq⟩ := d.step h hi hj
  have hs : (u.length i * ‖dv w u i‖)^2 ≤ d.L^2 * (d.δ⁻¹ * r) := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ hL.le (d.upper _ _) 2) hv (sq_nonneg _) (sq_nonneg _)
  have hc : w.cosine (i+1)^2 ≤ w.cosine (i+1)+u.cosine (i+1) := by
    nlinarith only [hC,w.cosine_le_one (i+1),u.cosine_pos (i+1)]
  have ht : (4*w.cosine (i+1) * ‖dq w u (i+1)‖)^2 ≤ 16 * (d.R * r) := by
    rw [mul_pow,mul_pow,show (4:ℝ)^2 = 16 by norm_num,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans hq) (by norm_num)
  have hsum {x y z : ℝ} : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    linarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  have hh := (pow_le_pow_left₀ (norm_nonneg _) (h.transverse_step hi hj) 2).trans hsum
  have hd := mul_nonneg (div_nonneg d.radius_pos.le d.incidence_pos.le) hr
  unfold base transverseSq
  unfold r at hs ht hd
  linarith only [hh,hs,ht,hd]

/-- Block. -/
theorem block (h : Agree w u (Icc i (i+d.K))) :
    transverseSq w u i ≤ (4^d.K*d.base) * (D w u i - D w u (i+d.K)) := by
  obtain ⟨j,hj,hj',hc⟩ := d.hit w i
  let r := D w u i - D w u (i+d.K)
  have hl : i ∈ Icc i (i+d.K) := ⟨le_rfl,by omega⟩
  have hh : i+d.K ∈ Icc i (i+d.K) := ⟨hl.2,le_rfl⟩
  have hr : 0 ≤ r := sub_nonneg.mpr (h.antitone hl hh hl.2)
  have hb := mul_nonneg d.base_pos.le hr
  have hm (k) (hk : k ∈ Ico i j) : k ∈ Icc i (i+d.K) ∧ k+1 ∈ Icc i (i+d.K) ∧
      d.base * (D w u k - D w u (k+1)) ≤ d.base*r := by
    have hp : k ∈ Icc i (i+d.K) := ⟨hk.1,hk.2.le.trans hj'⟩
    have hq : k+1 ∈ Icc i (i+d.K) := by simp only [mem_Ico,mem_Icc] at *; omega
    exact ⟨hp,hq,mul_le_mul_of_nonneg_left
      (sub_le_sub (h.antitone hl hp hp.1) (h.antitone hq hh hq.2)) d.base_pos.le⟩
  have he : transverseSq w u j ≤ d.base*r := by
    obtain ⟨hp,hq,hs⟩ := hm (j-1) (by simp only [mem_Ico]; omega)
    simpa only [sub_add_cancel] using (d.contact h hp hq (by simpa)).trans hs
  have hs (k) (hk : k ∈ Ico i j) := by
    obtain ⟨hp,hq,ht⟩ := hm k hk
    exact (d.projected h hp hq).trans (add_le_add_right ht _)
  rw [mul_assoc]
  exact (block_iterate _ hj.le hb he hs).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) hb)

end Control
end Flows.Billiards3D.Section

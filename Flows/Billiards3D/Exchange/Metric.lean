import Flows.Billiards3D.Geometry.Alignment
import Flows.Billiards3D.Geometry.Offset
import Flows.Billiards3D.Exchange.Cross
import Flows.Billiards3D.Exchange.Projection

/-! # The shifted section and the lattice quotient -/

open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
  {w u : Orbit T} {A : Set ℤ} {i : ℤ}

/-- The displacement after any translation.
The positions refer to their own ball centers. A translation to a
different lifted ball costs at least the uniform separation. -/
theorem radial_bound (T : Table) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (w u : Orbit T) (i : ℤ) (a : Fin 3 → ℤ),
      ‖dq w u i‖ ≤ B * ‖u.q i - (w.q i + lattice a)‖ := by
  obtain ⟨δ,hd⟩ := T.exists_sepBound
  obtain ⟨R,hR,hr⟩ := radius_bound T
  let B := max 1 (2*R/δ)
  have hb : 1 ≤ B := le_max_left _ _
  refine ⟨B,hb,fun w u i a => ?_⟩
  by_cases he : u.ball i = ((w.ball i).1,(w.ball i).2 + a)
  · have hx : dq w u i = u.q i - (w.q i + lattice a) := by
      unfold dq Orbit.radial
      rw [he]
      simp only [Table.ctr_add_lattice]
      abel
    rw [hx]
    exact le_mul_of_one_le_left (norm_nonneg _) hb
  have hv : ‖w.q i + lattice a - T.ctr (w.ball i).1 ((w.ball i).2+a)‖ =
      T.radius (w.ball i).1 := by
    rw [Table.ctr_add_lattice,add_sub_add_right_eq_sub]
    exact w.sphere i
  have hy := hd.far hv (show ((w.ball i).1,(w.ball i).2+a) ≠ ((u.ball i).1,(u.ball i).2)
    from Ne.symm he)
  have hz := norm_sub_le (u.q i - T.ctr (u.ball i).1 (u.ball i).2) (u.q i - (w.q i + lattice a))
  rw [sub_sub_sub_cancel_left] at hz
  have hu : ‖u.q i - T.ctr (u.ball i).1 (u.ball i).2‖ = T.radius (u.ball i).1 := u.sphere i
  have hl : δ ≤ ‖u.q i - (w.q i + lattice a)‖ := by linarith only [hy,hz,hu]
  exact (dq_bound w u hr i).trans (((div_le_iff₀ hd.1).mp (le_max_right _ _ :
    2*R/δ ≤ B)).trans (mul_le_mul_of_nonneg_left hl (zero_le_one.trans hb)))

/-- Shifted distance. -/
theorem shifted_distance (hT : T.FiniteHorizon) (w u : Orbit T) (i : ℤ) (a : Fin 3 → ℤ) :
    dist (u.atSection i) (tshift a (w.atSection i)) =
      max ‖u.q i - (w.q i + lattice a) + offset T • dv w u i‖ ‖dv w u i‖ := by
  rw [w.shifted hT,u.shifted hT,Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  change max ‖u.q i + offset T • u.v i - (w.q i + offset T • w.v i + lattice a)‖
    ‖u.v i - w.v i‖ = _
  unfold dv
  rw [smul_sub]
  congr 2
  abel

/-- Upper bound using the common lift. -/
theorem Agree.projected (h : Agree w u A) (hi : i ∈ A) (hT : T.FiniteHorizon)
    (S : Projection T M) :
    dist (w.point S i) (u.point S i) ≤ (1+offset T)*(‖dq w u i‖ + ‖dv w u i‖) := by
  obtain ⟨a,ha⟩ := h.positions
  rw [dist_comm,Orbit.point,Orbit.point,S.metric _ (u.in_model hT i) _ (w.in_model hT i)]
  refine (ciInf_le ⟨0,Set.forall_mem_range.mpr (fun _ => dist_nonneg)⟩ a).trans ?_
  rw [shifted_distance hT,← ha i hi]
  have ht := offset_pos hT
  have hq := norm_nonneg (dq w u i)
  have hv := norm_nonneg (dv w u i)
  refine max_le ((norm_add_le _ _).trans ?_) ?_
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    linarith only [hv,mul_nonneg ht.le hq]
  linarith only [hq,mul_nonneg ht.le (add_nonneg hq hv)]

/-- Lower bound on the quotient.
This direction requires no agreement of itineraries. -/
theorem projected_lower (hT : T.FiniteHorizon) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (S : Projection T M) (w u : Orbit T) (i : ℤ),
      ‖dq w u i‖ ≤ B * dist (w.point S i) (u.point S i) := by
  obtain ⟨K,hK,hb⟩ := radial_bound T
  have hk := zero_lt_one.trans_le hK
  have ht := offset_pos hT
  have hp := one_le_mul_of_one_le_of_one_le hK (le_add_of_nonneg_right ht.le : 1 ≤ 1+offset T)
  refine ⟨K*(1+offset T),hp,fun S w u i => ?_⟩
  rw [dist_comm,Orbit.point,Orbit.point,S.metric _ (u.in_model hT i) _ (w.in_model hT i),
    ← div_le_iff₀' (zero_lt_one.trans_le hp)]
  apply le_ciInf
  intro a
  rw [div_le_iff₀' (zero_lt_one.trans_le hp),mul_assoc,shifted_distance hT]
  refine (hb w u i a).trans (mul_le_mul_of_nonneg_left ?_ hk.le)
  let x := u.q i - (w.q i + lattice a)
  let y := offset T • dv w u i
  have hy : ‖y‖ = offset T * ‖dv w u i‖ := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  have hx := norm_sub_le (x+y) y
  rw [add_sub_cancel_right,hy] at hx
  rw [add_mul,one_mul]
  exact hx.trans (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left
    (le_max_right _ _) ht.le))

end Flows.Billiards3D.Section

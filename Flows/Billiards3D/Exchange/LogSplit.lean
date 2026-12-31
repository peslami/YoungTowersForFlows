import Flows.Billiards3D.Exchange.LogJac

/-! # The separation determinant at the intermediate collision -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {d : Control T} {R : ℝ} {w u : Orbit T} {i : ℤ} {A : Set ℤ}

/-- Separation pos. -/
theorem separation_pos (hT : T.FiniteHorizon) (d : Control T) (z : Orbit T) (i : ℤ) (m n : ℕ) :
    0 < separationArea z i m n :=
  (pow_pos (lt_min one_pos (mul_pos two_pos (inv_pos.mpr (bound_pos d)))) _).trans_le
    (separation_det z i hT d m n).2

/-- Separation expand. -/
theorem separation_expand (hT : T.FiniteHorizon) (d : Control T) (z : Orbit T)
    (i : ℤ) (m n : ℕ) (x : E3) :
    min 1 (2*(bound d)⁻¹) * ‖x‖^2 ≤
      ⟪x,expand (z.v i) (z.v i) (out z i m - future z i n) x⟫ := by
  have h := expand_pair (z.v_unit i) (A := 1) (fun _ h => h) x x
  rw [expand_eq (show (1:Op) (z.v i) = z.v i from rfl),one_apply_eq_self,one_apply_eq_self,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  rw [h,mul_add,expand_pair (z.v_unit i) (across_gap z i m n)]
  exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
    (separation hT d z i m n _).2.2)
    (mul_le_of_le_one_left (mul_self_nonneg _) (min_le_left _ _))

/-- Expand change. -/
theorem expand_change {v v' : E3} (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) (X Y : Op) :
    ‖expand v v X - expand v' v' Y‖ ≤ ‖X-Y‖ + (‖Y‖+1) * (2*‖v-v'‖) := by
  change ‖X*plane v+rank v-(Y*plane v'+rank v')‖ ≤ _
  rw [add_sub_add_comm,add_mul,one_mul,← add_assoc]
  exact (norm_add_le _ _).trans (add_le_add (plane_change hv hv' X Y)
    (rank_difference hv.le hv'.le))

/-- Separation norm. -/
theorem separation_norm (h : Bounds d R) (w u : Orbit T) (i : ℤ) (m n : ℕ) :
    ‖out w i m - future w i n‖ + 1 ≤ 7*R*inverseCos w u i := by
  have hp := zero_lt_one.trans_le h.one
  have hn := le_mul_of_one_le_right hp.le (inverseCos_one w u i)
  rw [future,sub_neg_eq_add]
  linarith only [norm_add_le (out w i m) (K w.rev (-i) n),
    out_norm h w i (cos_floor w u i).1 m,(K_upper d w.rev (-i) n).trans h.short,hn,h.one]

/-- Expansion on two different transverse planes.
All four source distances may vary independently. -/
theorem separation_change (h : Bounds d R) (ha : Agree w u A) (hi : i ∈ A)
    (m n p q : ℕ) :
    ‖expand (u.v i) (u.v i) (out u i p - future u i q) -
      expand (w.v i) (w.v i) (out w i m - future w i n)‖ ≤
      ‖K u i p-K w i m‖ + ‖K u.rev (-i) q-K w.rev (-i) n‖ +
        (16*R^2 + 8*R*d.δ⁻¹ + 14*R)*cost w u i := by
  have hp := zero_lt_one.trans_le h.one
  refine (expand_change (u.v_unit i) (w.v_unit i) _ _).trans ?_
  have he := mul_le_mul_of_nonneg_right (separation_norm h w u i m n)
    (show 0 ≤ 2*‖u.v i-w.v i‖ by positivity)
  have hl := mul_le_mul_of_nonneg_left (rotation_cost w u i) hp.le
  have hm : ‖(out u i p-future u i q)-(out w i m-future w i n)‖ ≤
      ‖out u i p-out w i m‖ + ‖K u.rev (-i) q-K w.rev (-i) n‖ := by
    rw [future,future,sub_neg_eq_add,sub_neg_eq_add,add_sub_add_comm]
    exact norm_add_le _ _
  linarith only [he,hl,hm,out_change d ha hi (h.radius _) h.one m p]

/-- The logarithm of the determinant at the intermediate collision.
Only the two incoming curvatures and the local incidence error remain. -/
theorem log_separation (hT : T.FiniteHorizon) (d : Control T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w u : Orbit T) (i : ℤ), Agree w u {i} →
      ∀ m n p q : ℕ,
      |log (separationArea u i p q) - log (separationArea w i m n)| ≤
        C * (‖K u i p-K w i m‖ + ‖K u.rev (-i) q-K w.rev (-i) n‖ + cost w u i) := by
  obtain ⟨R,h⟩ := bounds d
  let L := 16*R^2 + 8*R*d.δ⁻¹ + 14*R
  have hp := zero_lt_one.trans_le h.one
  have hv := d.gap.1
  have hl : 0 < L := by unfold L; positivity
  have ha := lt_min one_pos (mul_pos two_pos (inv_pos.mpr (bound_pos d)))
  refine ⟨3*((1+L)*(min 1 (2*(bound d)⁻¹))⁻¹),by positivity,?_⟩
  intro w u i hw m n p q
  have hu := separation_pos hT d u i p q
  have hw' := separation_pos hT d w i m n
  unfold separationArea area at hu hw' ⊢
  refine (log_det_lipschitz hu hw' ha (separation_expand hT d u i p q)
    (separation_expand hT d w i m n)).trans ?_
  rw [mul_assoc 3,mul_right_comm (1+L)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr ha).le
  have hh := separation_change h hw (mem_singleton i) m n p q
  have hn := mul_nonneg hl.le (add_nonneg (norm_nonneg (K u i p-K w i m))
    (norm_nonneg (K u.rev (-i) q-K w.rev (-i) n)))
  unfold L at hn ⊢
  linarith only [hh,hn,cost_nonneg w u i]
end Flows.Billiards3D.Section.Curvature

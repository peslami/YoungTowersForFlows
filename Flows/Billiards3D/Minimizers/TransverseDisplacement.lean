import Flows.Billiards3D.Exchange.Follow

/-! # Transverse displacement of a polygon before testing its itinerary

The flight comparison is relative to a single regular reference half. The polygon
vertices are only known to lie in the corresponding closed balls.
-/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} (d : Control T) {w : Orbit T} {x : Positions} {i : ℤ}

/-- An a priori length bound even for an obstructed polygon leg. -/
theorem leg_upper (hi : x i ∈ zone T (w.ball i))
    (hj : x (i+1) ∈ zone T (w.ball (i+1))) :
    length x i ≤ d.L + 4 * d.R := by
  have he : x (i+1) - x i = a w x (i+1) - a w x i + w.length i • w.v i := by
    unfold a
    rw [w.flight]
    abel
  rw [length, he]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (w.length_pos _), w.v_unit, mul_one]
  have hb (j : ℤ) (h : x j ∈ zone T (w.ball j)) : ‖a w x j‖ ≤ 2*d.R :=
    (a_bound h).trans (mul_le_mul_of_nonneg_left (d.radius _) (by norm_num))
  linarith only [hb i hi, hb (i+1) hj, d.upper w i]

private theorem leg_change {D : ℝ} (hD : 0 ≤ D)
    (hi : x i ∈ zone T (w.ball i)) (hj : x (i+1) ∈ zone T (w.ball (i+1)))
    (hb : ‖b w x i‖ ≤ D)
    (ha : w.cosine (i+1) * ‖a w x (i+1)‖^2 ≤ D^2) :
    ‖transverse (w.v (i+1)) (a w x (i+1)) - transverse (w.v i) (a w x i)‖ ≤
      (d.L + 4*d.R + 4)*D := by
  obtain ⟨δ,hd⟩ := T.exists_sepBound
  have hl := hd.1.trans_le (leg hd hi hj)
  have he : a w x (i+1) - a w x i =
      length x i • velocity x i - w.length i • w.v i := by
    unfold a
    rw [flight hl, w.flight]
    abel
  have hf : transverse (w.v i) (a w x (i+1)) - transverse (w.v i) (a w x i) =
      length x i • transverse (w.v i) (b w x i) := by
    rw [← transverse.sub, he, transverse.sub, transverse.smul, transverse.smul,
      b, transverse.sub, transverse.self (w.v_unit i), smul_zero, sub_zero, sub_zero]
  have hs := transverse.change (a w x (i+1)) (w.v_unit (i+1)) (w.v_unit i)
  rw [norm_sub_rev (w.v i), w.turning] at hs
  have hc : w.cosine (i+1) * ‖a w x (i+1)‖ ≤ D := by
    have hp := (w.cosine_pos (i+1)).le
    apply (sq_le_sq₀ (mul_nonneg hp (norm_nonneg _)) hD).mp
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_right hp (w.cosine_le_one _))
      (sq_nonneg _)).trans ha
  refine (norm_sub_le_norm_sub_add_norm_sub _ (transverse (w.v i) (a w x (i+1))) _).trans ?_
  rw [hf, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  have hu := mul_le_mul (leg_upper d hi hj)
    ((transverse.norm_le _ (w.v_unit i)).trans hb) (norm_nonneg _) (hl.le.trans (leg_upper d hi hj))
  linarith only [hu, hs, hc]

private theorem sum_changes (f : ℤ → E3) {l r : ℤ} {B : ℝ}
    (h : ∀ k ∈ Ico l r, ‖f (k+1) - f k‖ ≤ B)
    (j : ℤ) (hl : l ≤ j) (n : ℕ) (hr : j + n ≤ r) :
    ‖f (j+n) - f j‖ ≤ n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := h (j+n) (by simp only [mem_Ico]; omega)
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc, add_mul, one_mul, add_comm (_ * B)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f (j+n)) _).trans (add_le_add hs (ih (by omega)))

/-- A projected displacement estimate on either half of the word.
A block of length at least K contains a definite reference incidence close to
the specified leg. For a shorter block use the prescribed endpoint estimate. -/
theorem projected_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Orbit T) (x : Positions) (l r i : ℤ) (D : ℝ),
      0 ≤ D → l ≤ i → i < r →
      (∀ j ∈ Icc l r, x j ∈ zone T (w.ball j)) →
      (∀ j ∈ Ico l r, ‖b w x j‖ ≤ D) →
      (∀ j ∈ Icc l r, w.cosine j * ‖a w x j‖^2 ≤ D^2) →
      (l + (d.K : ℤ) ≤ r ∨ ‖a w x l‖ ≤ D ∨ ‖a w x r‖ ≤ D) →
      ∃ t : ℝ, ‖a w x i - t • w.v i‖ ≤ C*D := by
  have hc := d.incidence_pos
  have hL := d.upper_pos
  have hR := d.radius_pos
  let A := d.L + 4*d.R + 4
  have hA : 0 < A := by unfold A; positivity
  refine ⟨d.K*A + (1+d.c⁻¹), by positivity, ?_⟩
  intro w x l r i D hD hl hr hz hb ha he
  have small {j : ℤ} (h : ‖a w x j‖ ≤ D) : ‖a w x j‖ ≤ (1 + d.c⁻¹)*D :=
    h.trans (le_mul_of_one_le_left hD (le_add_of_nonneg_right (by positivity)))
  obtain ⟨j, hj, hij, hji, hq⟩ : ∃ j ∈ Icc l r, i ≤ j+d.K ∧ j ≤ i+d.K ∧
      ‖a w x j‖ ≤ (1 + d.c⁻¹)*D := by
    by_cases hw : l + (d.K : ℤ) ≤ r
    · obtain ⟨j,hj,hj',hg⟩ := d.hit w (max l (i-d.K))
      have hm : j ∈ Icc l r := by simp only [mem_Icc]; omega
      refine ⟨j, hm, by omega, by omega, ?_⟩
      have hu := w.cosine_le_one j
      have hs : d.c^2 ≤ w.cosine j :=
        (show d.c^2 ≤ d.c by rw [sq]; exact mul_le_of_le_one_right hc.le (hg.trans hu)).trans hg
      have hv : d.c * ‖a w x j‖ ≤ D := by
        apply (sq_le_sq₀ (mul_nonneg hc.le (norm_nonneg _)) hD).mp
        rw [mul_pow]
        exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans (ha j hm)
      exact ((le_inv_mul_iff₀ hc).mpr hv).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hD)
    rcases he.resolve_left hw with h|h
    · exact ⟨l, ⟨le_rfl, by omega⟩, by omega, by omega, small h⟩
    · exact ⟨r, ⟨by omega, le_rfl⟩, by omega, by omega, small h⟩
  let f := fun k => transverse (w.v k) (a w x k)
  have stepBound (k : ℤ) (hk : k ∈ Ico l r) : ‖f (k+1) - f k‖ ≤ A*D := by
    have hn : k+1 ∈ Icc l r := by simp only [mem_Icc, mem_Ico] at *; omega
    exact leg_change d hD (hz k ⟨hk.1,hk.2.le⟩) (hz _ hn) (hb k hk) (ha _ hn)
  have tel (p q : ℤ) (hp : l ≤ p) (hq' : q ≤ r) (hpq : p ≤ q) (hw : q ≤ p+d.K) :
      ‖f q - f p‖ ≤ d.K*(A*D) := by
    have ht := sum_changes f stepBound p hp (q-p).toNat (by omega)
    rw [show p + ((q-p).toNat : ℤ) = q by omega] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by omega)) (mul_nonneg hA.le hD))
  have hdiff : ‖f i - f j‖ ≤ d.K*(A*D) := by
    rcases le_total j i with h|h
    · exact tel j i hj.1 hr.le h hij
    rw [norm_sub_rev]
    exact tel i j hl hj.2 h hji
  refine ⟨⟪w.v i, a w x i⟫, ?_⟩
  change ‖f i‖ ≤ _
  rw [add_mul, mul_assoc]
  exact (norm_le_norm_sub_add (f i) (f j)).trans
    (add_le_add hdiff ((transverse.norm_le _ (w.v_unit j)).trans hq))

end Flows.Billiards3D.Section.Polygon

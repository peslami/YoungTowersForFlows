import Flows.Billiards3D.Exchange.Bounce

/-! # Reflection and incidence from errors in the velocities of a finite join

The bounds on each leg use only its supplying orbit. At the join the outgoing
velocity is compared also with that of the past orbit. No agreement of the
two words away from zero is used. -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {x : Positions} {n : ℕ} {i : ℤ}

/-- The incidence cosine supplied by the past through zero and by the future thereafter. -/
def sourceCos (w u : Orbit T) (i : ℤ) : ℝ :=
  if i ≤ 0 then w.cosine i else u.cosine i

theorem sourceCos_pos (w u : Orbit T) (i : ℤ) : 0 < sourceCos w u i := by
  unfold sourceCos
  split
  · exact w.cosine_pos i
  · exact u.cosine_pos i

/-- Strict specular turns and the two signed incidence bounds for each leg. -/
structure Turns (n : ℕ) (w u : Orbit T) (x : Positions) : Prop where
  bounce : ∀ i, Interior (some n) i → Bounce T (splice w u) x i (sourceCos w u i / 2)
  out : ∀ i, Leg (some n) i → sourceCos w u i / 2 ≤ ⟪velocity x i,T.nrm (x i)⟫
  incoming : ∀ i, Leg (some n) i → ⟪velocity x i,T.nrm (x (i+1))⟫ ≤ -(sourceCos w u (i+1) / 2)

/-- Two nearby incident velocities force a positive jump before physicality is known. -/
theorem jump_of_velocity_errors (hl : ‖b w x (i-1)‖ ≤ w.cosine i / 4)
    (hr : ‖b w x i‖ ≤ w.cosine i / 4) : w.cosine i ≤ ‖jump x i‖ := by
  have hv := w.turning (i-1)
  rw [sub_add_cancel] at hv
  have hj : w.v i - w.v (i-1) = jump x i - (b w x i-b w x (i-1)) := by
    unfold jump b
    abel
  rw [hj] at hv
  linarith only [hv, w.cosine_pos i,
    norm_sub_le (jump x i) (b w x i-b w x (i-1)),
    (norm_sub_le _ _).trans (add_le_add hr hl)]

/-- A lower bound on the jump makes the supporting corner a genuine reflection. -/
theorem Joined.bounce_of_jump (h : Joined (some n) w u x) (hi : Interior (some n) i)
    (hj : sourceCos w u i ≤ ‖jump x i‖) :
    Bounce T (splice w u) x i (sourceCos w u i / 2) := by
  have hp := (sourceCos_pos w u i).trans_le hj
  obtain ⟨ha,hl,hr⟩ := active (h.corner i hi) h.near (h.positive _) (h.positive _) hp
  have hsph : ‖x i - T.ctr (splice w u i).1 (splice w u i).2‖ =
      T.radius (splice w u i).1 := by
    rw [ha,norm_smul,Real.norm_eq_abs,abs_of_pos (T.radius_pos _),unit_norm hp,mul_one]
  have hn : T.nrm (x i) = unit (jump x i) := by
    rw [Table.nrm_eq hsph,ha,inv_smul_smul₀ (T.radius_pos _).ne']
  refine ⟨hsph,?_,?_,?_⟩
  · rw [hn,hl]
    linarith only [hj]
  · rw [hn,hr]
    linarith only [hj]
  rw [hn,hr,mul_neg,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),neg_smul,
    sub_neg_eq_add,unit_scale hp,jump]
  abel

/-- Uniform incidence relative to each supplying orbit, including the finite endpoints. -/
theorem Joined.turns (h : Joined (some n) w u x)
    (hl : ∀ i, Leg (some n) i → i < 0 →
      ‖b w x i‖ ≤ w.cosine i / 4 ∧ ‖b w x i‖ ≤ w.cosine (i+1) / 4)
    (hr : ∀ i, Leg (some n) i → 0 ≤ i →
      ‖b u x i‖ ≤ u.cosine i / 4 ∧ ‖b u x i‖ ≤ u.cosine (i+1) / 4)
    (hz : ‖b w x 0‖ ≤ w.cosine 0 / 4) : Turns n w u x := by
  have hb : ∀ i, Interior (some n) i → Bounce T (splice w u) x i (sourceCos w u i / 2) := by
    intro j hj
    apply h.bounce_of_jump hj
    by_cases hneg : j ≤ 0
    · rw [sourceCos, ite_eq_left hneg]
      apply jump_of_velocity_errors
      · simpa only [sub_add_cancel] using (hl _ hj.left (by omega)).2
      rcases hneg.eq_or_lt with rfl | hlt
      · exact hz
      exact (hl _ hj.right hlt).1
    rw [sourceCos, ite_eq_right hneg]
    apply jump_of_velocity_errors
    · simpa only [sub_add_cancel] using (hr _ hj.left (by omega)).2
    exact (hr _ hj.right (by omega)).1
  refine ⟨hb,?_,?_⟩
  · intro j hj
    have hn := h.middle n rfl
    have hj₁ := hj.1 n rfl
    have hj₂ := hj.2 n rfl
    by_cases he : j = -(n:ℤ)
    · have hn' : j < 0 := by omega
      have hx : x j = w.q j := by rw [he]; exact (h.ends n rfl).1
      rw [sourceCos, ite_eq_left hn'.le, hx, contact_normal]
      have hu := (abs_le.mp ((velocity_error w j j x).trans (hl j hj hn').1)).1
      have hp := w.cosine_pos j
      unfold Orbit.cosine at hu hp ⊢
      linarith only [hu,hp]
    exact (hb j (by intro m hm; cases hm; omega)).out
  intro j hj
  have hn := h.middle n rfl
  have hj₁ := hj.1 n rfl
  have hj₂ := hj.2 n rfl
  by_cases he : j+1 = (n:ℤ)
  · have hx : x (j+1) = u.q (j+1) := by rw [he]; exact (h.ends n rfl).2
    rw [sourceCos, ite_eq_right (by omega : ¬j+1 ≤ 0), hx, contact_normal]
    have hv := (abs_le.mp ((velocity_error u j (j+1) x).trans (hr j hj (by omega)).2)).2
    rw [u.incoming_cosine] at hv
    linarith only [hv,u.cosine_pos (j+1)]
  simpa only [add_sub_cancel_right] using
    (hb (j+1) (by intro m hm; cases hm; omega)).incoming

/-- The squared endpoint margins retain at least a quarter of the reference value. -/
theorem Turns.squared (h : Turns n w u x) (hi : Leg (some n) i) (r s : ℝ) :
    r^2 * sourceCos w u i ^ 2 / 4 ≤ r^2 * ⟪velocity x i,T.nrm (x i)⟫ ^ 2 ∧
    s^2 * sourceCos w u (i+1) ^ 2 / 4 ≤ s^2 * ⟪velocity x i,T.nrm (x (i+1))⟫ ^ 2 := by
  have aux (t z c : ℝ) (hc : 0 < c) (hz : c/2 ≤ z) :
      t^2 * c^2 / 4 ≤ t^2 * z^2 := by
    rw [show t^2 * c^2 / 4 = t^2 * (c/2)^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hc).le hz _) (sq_nonneg _)
  refine ⟨aux _ _ _ (sourceCos_pos w u i) (h.out i hi),?_⟩
  have ha := aux s (-⟪velocity x i,T.nrm (x (i+1))⟫) _ (sourceCos_pos w u (i+1))
    (by linarith only [h.incoming i hi])
  rwa [neg_sq] at ha

end Flows.Billiards3D.Section.Polygon
end

import Flows.Billiards3D.Minimizers.MinimizingBridges
import Flows.Billiards3D.Endpoints.EndResult

/-! # From closed-ball minimizers to regular collision segments

Only the supplied finite flights are used. At the last vertex the outgoing
velocity is the reflection of the last flight, not a free polygon coordinate.
-/
open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {x : Positions} {i : ℤ} {n : ℕ} {α k : ℝ}

theorem Joined.on_sphere (h : Joined (some n) w u x) (ht : Turns n w u x)
    (hi : Inside (some n) i) :
    ‖x i - T.ctr (splice w u i).1 (splice w u i).2‖ = T.radius (splice w u i).1 := by
  have hn := h.middle n rfl
  have hi' := hi n rfl
  by_cases hl : i = -(n:ℤ)
  · subst i
    rw [splice_left _ _ hn.1.le,(h.ends n rfl).1]
    exact w.sphere _
  by_cases hr : i = (n:ℤ)
  · subst i
    rw [splice_right h.common hn.2.le,(h.ends n rfl).2]
    exact u.sphere _
  exact (ht.bounce i (by intro m hm; cases hm; omega)).sphere

theorem SafeLeg.far {m : ℝ} (d : Control T) (hm : 0 < m)
    (h : SafeLeg w x i m) (z : Word T)
    (hl : z i = w.ball i) (hr : z (i+1) = w.ball (i+1)) :
    ∃ r : ℝ, 0 < r ∧ Far T z x i r := by
  have hd := d.radius_pos
  let r := min 1 (m / (2*d.R+1))
  have hp : 0 < r := by unfold r; positivity
  have hs : r ≤ 1 := min_le_left _ _
  have ht : r * (2*d.R+1) ≤ m := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨r,hp,?_⟩
  intro b hb hb' t htime
  rw [hl] at hb
  rw [hr] at hb'
  apply (sq_le_sq₀ (add_nonneg (T.radius_pos _).le hp.le) (norm_nonneg _)).mp
  nlinarith only [h.third b hb hb' t htime,ht,
    mul_le_mul_of_nonneg_right (d.radius b.1) hp.le,
    mul_le_mul_of_nonneg_left hs hp.le]

theorem Physical.transverse_leg (hp : Physical n w u x α k)
    (d : Control T) (hk : 0 < k) (h : Joined (some n) w u x)
    (hi : Leg (some n) i) : Transverse T (splice w u) x i := by
  have hs := h.on_sphere hp.turns hi.1
  have hf := h.on_sphere hp.turns hi.2
  have ha := (half_pos (sourceCos_pos w u i)).trans_le (hp.turns.out i hi)
  have hb := (hp.turns.incoming i hi).trans_lt (neg_neg_of_pos (half_pos (sourceCos_pos w u _)))
  rw [Table.nrm_eq hs,real_inner_smul_right] at ha
  rw [Table.nrm_eq hf,real_inner_smul_right] at hb
  refine ⟨h.positive i,hs,pos_of_mul_pos_right ha (inv_pos.mpr (T.radius_pos _)).le,hf,?_,?_⟩
  · exact lt_of_not_ge (fun hn => hb.not_ge (mul_nonneg (inv_pos.mpr (T.radius_pos _)).le hn))
  have hm : 0 < k*scale α i / (4*exp α) :=
    div_pos (mul_pos hk (scale_pos _ _)) (by positivity)
  rcases lt_or_ge i 0 with ht|ht
  · exact (hp.past i ⟨(hi.1 n rfl).1,ht⟩).far d hm _
      (splice_left _ _ ht.le) (splice_left _ _ (by omega))
  exact (hp.future i ⟨ht,by have := (hi.2 n rfl).2; omega⟩).far d hm _
    (splice_right h.common ht) (splice_right h.common (by omega))

/-- Realize both fixed endpoints and all intermediate states. -/
theorem Physical.realize (hp : Physical n w u x α k)
    (d : Control T) (hk : 0 < k) (h : Joined (some n) w u x) :
    Crossed (some n) w u (states T (some n) x) ∧
    ∀ i, Inside (some n) i → (states T (some n) x i).1 = x i := by
  have ht := fun j (hj : Leg (some n) j) => hp.transverse_leg d hk h hj
  have hq := fun j (hj : Inside (some n) j) => position h.middle ht hj
  refine ⟨⟨segment h.middle ht (fun j hj => ⟨_,hp.turns.bounce j hj⟩),
    h.middle,h.common,?_⟩,hq⟩
  intro m hm
  cases hm
  rw [hq _ (by intro j hj; cases hj; omega),hq _ (by intro j hj; cases hj; omega)]
  exact h.ends n rfl

end Flows.Billiards3D.Section.Polygon
end

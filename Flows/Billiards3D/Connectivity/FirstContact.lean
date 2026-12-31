import Flows.Billiards3D.Connectivity.BackwardOrbits
/-! # Recover the transverse base from the first past contact -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Passage
open Curvature Pencil
local notation "X" => E3 × E3
variable {T : Table} {x : Positions} {z : Word T} {a : ℕ → Orbit T} {i : ℤ}
  {j : ℕ} {b : Label T} {m : Fin T.k} {u v w : X} {s t : ℝ}

theorem angle (hx : Converges a x z) (i : ℤ) :
    ⟪velocity (fun l => x (-l)) (-i),T.nrm (x i)⟫ = ⟪velocity x i,T.nrm (x i)⟫ := by
  have h := hx.reversed.cosine (-i)
  simp only [Orbit.cosine_rev,neg_neg] at h
  exact tendsto_nhds_unique h (hx.cosine i)

theorem out_angle (_hx : Converges a x z) (he : state x 0 = out T m u) (hu : u ∈ Ω) :
    0 < ⟪velocity x 0,T.nrm (x 0)⟫ := by
  have hq : x 0 = T.ctr m 0 + T.radius m • direct u.1 := congrArg Prod.fst he
  have hp : velocity x 0 = direct u.2 := congrArg Prod.snd he
  have hs : ‖x 0 - T.ctr m 0‖ = T.radius m := by
    rw [hq,add_sub_cancel_left,norm_smul,direct_norm (nonzero hu).1,Real.norm_eq_abs,
      abs_of_pos (T.radius_pos _),mul_one]
  rw [Table.nrm_eq hs,hq,hp,add_sub_cancel_left,inv_smul_smul₀ (T.radius_pos _).ne',
    real_inner_comm,direct,direct,real_inner_smul_left,real_inner_smul_right]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (nonzero hu).1))
    (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (nonzero hu).2)) hu)

theorem after_strict (hx : Converges a x z) (hn : ∀ b : Label T, ¬ IncomingMark T x i b) :
    0 < ⟪velocity x (i+1),T.nrm (x (i+1))⟫ := by
  have ha := ge_of_tendsto' (hx.cosine (i+1)) (fun n => ((a n).cosine_pos _).le)
  apply lt_of_le_of_ne ha
  intro h
  have hh : ⟪velocity x i,T.nrm (x (i+1))⟫ = 0 := by
    apply tendsto_nhds_unique ((hx.direction i).inner (hx.normal (i+1)))
    have hc := (hx.cosine (i+1)).neg
    rw [← h, neg_zero] at hc
    exact hc.congr fun n => ((a n).incoming_cosine i).symm
  apply hn (z (i+1))
  have hs := hx.sphere (i+1)
  rw [Table.nrm_eq hs,real_inner_smul_right] at hh
  exact ⟨length x i,⟨hx.positive i,le_rfl⟩,by rw [← flight (hx.positive i)];exact hs,
    by rw [← flight (hx.positive i)];exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (T.radius_pos _).ne')⟩

theorem back_prefix (hx : Converges a x z) (h₀ : 0 < ⟪velocity x 0,T.nrm (x 0)⟫)
    (hn : ∀ l : ℕ, l < j → ∀ b : Label T, ¬ IncomingMark T x l b) (ht : 0 < t) :
    Back T (retrace x j t) (state (fun l => x (-l)) 0) := by
  induction j generalizing t with
  | zero =>
    rw [Nat.cast_zero]
    exact retrace_step hx h₀ ht (by rw [neg_zero]; exact Back.refl _ _)
  | succ j ih =>
    rw [Nat.cast_succ]
    refine retrace_step hx (after_strict hx (hn j (by omega))) ht ?_
    rw [retrace_link hx]
    exact ih (fun l hl => hn _ (by omega)) (hx.positive _)

theorem first_mark (hn : ¬ clearSide T x) :
    ∃ (j : ℕ) (b : Label T), IncomingMark T x j b ∧
      ∀ l : ℕ, l < j → ∀ b : Label T, ¬ IncomingMark T x l b := by
  classical
  unfold clearSide at hn
  push Not at hn
  exact ⟨Nat.find hn, (Nat.find_spec hn).choose,(Nat.find_spec hn).choose_spec,
    fun l hl c hc => Nat.find_min hn hl ⟨c,hc⟩⟩

theorem first_past (hx : Converges a x z) (he : state x 0 = out T m u) (hu : u ∈ Ω)
    (hn : ¬ clearSide T (fun l => x (-l))) :
    ∃ (b : Label T) (q p : E3), ‖p‖ = 1 ∧ ‖q - T.ctr b.1 b.2‖ = T.radius b.1 ∧
      ⟪p,q - T.ctr b.1 b.2⟫ = 0 ∧ Back T (q,p) (out T m u) := by
  obtain ⟨j,b,⟨t,ht,hs,hp⟩,hl⟩ := first_mark hn
  have h₀ := angle hx 0
  rw [neg_zero] at h₀
  have h := back_prefix hx.reversed (by rw [neg_zero,h₀];exact out_angle hx he hu) hl ht.1
  simp only [neg_neg,he] at h
  refine ⟨b,_,_,?_,?_,?_,h⟩
  · rw [norm_neg];exact velocity_unit (hx.reversed.positive _)
  · exact hs
  · rw [inner_neg_left,hp,neg_zero]

theorem clear_of_noMore (hx : Converges a x z) (h : NoMore T (state x 0)) : clearSide T x := by
  have hh (l : ℕ) : NoMore T (state x l) := by
    induction l with
    | zero => simpa using h
    | succ l ih =>
      rw [Nat.cast_succ]
      exact hx.later_free (t:=0) (by rw [flow0_zero'];exact ih) (hx.positive l)
  rintro l c ⟨t,ht,hs,hp⟩
  exact (hh l).excludes (velocity_unit (hx.positive l)) ht.1 (b:=c) hs hp
end Flows.Billiards3D.Section.Polygon.Passage
end

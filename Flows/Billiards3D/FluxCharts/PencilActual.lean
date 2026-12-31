import Flows.Billiards3D.TangentDirections.PencilProduct
import Flows.Billiards3D.Tangencies.ContactSheet

/-! # The strict incoming branch of a limiting collision sequence -/
open Billiard3D Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Pencil
local notation "X" => E3 × E3
variable {v : X} {n p q y : E3} {r t l : ℝ}

variable {T : Table} {a : ℕ → Orbit T} {z : Word T} {i : ℤ} {w : Orbit T} {j : ℕ}

def wordPrefix (z : Word T) (i : ℤ) : ℕ → Walls
  | 0 => []
  | n+1 => wall (z (i+1)) :: wordPrefix z (i+1) n

theorem actual_from (j : ℕ) (i : ℤ)
    (h : ∀ k : ℕ, k ≤ j → w.ball (i+k) = z (i+k)) :
    route (wordPrefix z i j) (w.col i) = w.col (i+j) := by
  induction j generalizing i with
  | zero => simp [route,wordPrefix]
  | succ j ih =>
    have hh := h 1 (by omega)
    rw [Nat.cast_one] at hh
    rw [wordPrefix,route,Function.comp_apply,← hh]
    have he : advance (wall (w.ball (i+1))) (w.col i) = w.col (i+1) :=
      Curvature.arrival_col w i
    rw [he,ih,show i+1+j = i+↑(j+1) by omega]
    intro k hk
    rw [show i+1+k = i+↑(k+1) by omega]
    exact h (k+1) (by omega)

theorem actual (h : ∀ k : ℕ, k ≤ j → w.ball k = z k) :
    route (wordPrefix z 0 j) (w.col 0) = w.col j := by
  simpa using actual_from (w := w) (z := z) j 0 (by simpa using h)

variable {x : Positions}

theorem state_mem (hx : Converges a x z) (i : ℤ) : state x i ∈ T.M := by
  refine ⟨velocity_unit (hx.positive i),(z i).1,(z i).2,hx.sphere i,?_⟩
  have ht := ge_of_tendsto' (hx.cosine i) (fun n => ((a n).cosine_pos _).le)
  rw [Table.nrm_eq (hx.sphere i),real_inner_smul_right] at ht
  exact nonneg_of_mul_nonneg_right ht (inv_pos.mpr (T.radius_pos _))

theorem strict_step (hT : T.FiniteHorizon) (hx : Converges a x z)
    (hn : ∀ b : Label T, ¬ IncomingMark T x i b) :
    ∃ hit : Hit (T.ctr (z (i+1)).1 (z (i+1)).2) (T.radius (z (i+1)).1) (state x i),
      ⟪(state x i).2,hit.normal⟫ < 0 ∧ 4*offset T ≤ hit.τ ∧
      advance (wall (z (i+1))) (state x i) = state x (i+1) := by
  have hs := hx.sphere (i+1)
  have hf := flight (hx.positive i)
  have ha : ⟪velocity x i,T.nrm (x (i+1))⟫ ≤ 0 := by
    apply le_of_tendsto' ((hx.direction i).inner (hx.normal (i+1)))
    intro n
    rw [(a n).incoming_cosine]
    exact neg_nonpos.mpr ((a n).cosine_pos _).le
  have hi : ⟪velocity x i,T.nrm (x (i+1))⟫ < 0 := by
    apply lt_of_le_of_ne ha
    intro he
    apply hn (z (i+1))
    refine ⟨length x i,⟨hx.positive i,le_rfl⟩,?_⟩
    rw [← hf]
    rw [Table.nrm_eq hs,real_inner_smul_right] at he
    exact ⟨hs,(mul_eq_zero.mp he).resolve_left (inv_ne_zero (T.radius_pos _).ne')⟩
  let hit : Hit (T.ctr (z (i+1)).1 (z (i+1)).2) (T.radius (z (i+1)).1) (state x i) :=
    ⟨length x i,(hx.positive i).le,by rw [state,← hf];exact hs,
      by rw [state,← hf];rwa [Table.nrm_eq hs] at ha⟩
  have hm : hit.normal = T.nrm (x (i+1)) := by
    rw [Table.nrm_eq hs,Hit.normal]
    change _ • (x i+length x i • velocity x i - _) = _
    rw [← hf]
  have hg : ⟪(state x i).2,hit.normal⟫ < 0 := hm.symm ▸ hi
  refine ⟨hit,hg,ge_of_tendsto' (hx.time i) (fun n =>
    (offset_separation hT).le_tau1 (Table.MPos_subset_M ((a n).outgoing i)) ((a n).hit i)),?_⟩
  apply Prod.ext
  · change colPoint _ _ _ = x (i+1)
    rw [wall,← hit.point_eq (T.radius_pos _) (hit.colDisc_pos (T.radius_pos _) hg).2]
    exact hf.symm
  · rw [wall,reflected hit (T.radius_pos _) hg,hm]
    exact (hx.reflection i).symm

theorem regular_from (hT : T.FiniteHorizon) (hx : Converges a x z) (j : ℕ) (i : ℤ)
    (hn : ∀ k : ℕ, k < j → ∀ c : Label T, ¬ IncomingMark T x (i+k) c) :
    Regular (4*offset T) (wordPrefix z i j) (state x i) ∧
    route (wordPrefix z i j) (state x i) = state x (i+j) := by
  induction j generalizing i with
  | zero => exact ⟨.nil _,by simp [wordPrefix,route]⟩
  | succ j ih =>
    obtain ⟨hit,hg,hl,he⟩ := strict_step (i := i) hT hx (by simpa using hn 0 (by omega))
    obtain ⟨h₁,h₂⟩ := ih (i+1) (by
      intro k hk
      rw [show i+1+k = i+↑(k+1) by omega]
      exact hn (k+1) (by omega))
    rw [wordPrefix,route,Function.comp_apply,he,h₂,show i+1+j = i+↑(j+1) by omega]
    exact ⟨.step hit (T.radius_pos _) hg hl (by rw [← wall,he];exact h₁),rfl⟩

theorem marked (hT : T.FiniteHorizon) (hx : Converges a x z) {b : Label T}
    (hn : ∀ k : ℕ, k < j → ∀ c : Label T, ¬ IncomingMark T x k c)
    (hm : IncomingMark T x j b) :
    Regular (4*offset T) (wordPrefix z 0 j) (state x 0) ∧
    route (wordPrefix z 0 j) (state x 0) = state x j ∧
    4*offset T ≤ -tanS (T.ctr b.1 b.2) (state x j) ∧
    tanH (T.ctr b.1 b.2) (T.radius b.1) (state x j) = 0 := by
  obtain ⟨ha,hb⟩ := regular_from hT hx j 0 (by simpa using hn)
  refine ⟨ha,by simpa using hb,?_⟩
  obtain ⟨t,ht,hs,hp⟩ := hm
  have hh : 4*offset T ≤ t := le_of_not_gt fun h =>
    ((offset_separation hT).out (state_mem hx j) ht.1 h b.1 b.2).ne hs.symm
  have he : tanS (T.ctr b.1 b.2) (state x j) = -t := by
    rw [add_sub_right_comm,real_inner_comm,inner_add_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,velocity_unit (hx.positive _),one_pow,mul_one] at hp
    exact eq_neg_of_add_eq_zero_left hp
  rw [tanH,tanPerp,he,neg_neg,neg_smul,sub_neg_eq_add]
  change _ ∧ ‖x j - _ + t • velocity x j‖ ^ 2 - _ = _
  rw [sub_add_eq_add_sub,hs,sub_self]
  exact ⟨hh,rfl⟩

end Flows.Billiards3D.Section.Polygon.Pencil
end

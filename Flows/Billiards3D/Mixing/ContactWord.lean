import Flows.Billiards3D.Mixing.ContactScales
import Flows.Framework.Criteria.ContactMixing

/-! # Contraction for a finite common past -/

open Billiard3D Real MeasureTheory Set Filter Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Branches
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}
    {A : Block S} [MetricSpace A.I] [MetricSpace A.J] {γ L : ℝ}
    {R : Steps S} {k : ℕ} {ι : Type} (P : Branches A R ι γ k)

/-- The inverse branch in physical time indices. -/
theorem prev_branch (i : ι) (x : A.first.support) (y : A.J) :
    R.prev^[P.n i] (A.point (x.val,P.e i y)) = A.point ((P.inv i x).val,y) := by
  have hh := P.hit i _ (P.inside i x) y
  have he := (A.revisit_inv R.next_maps R.prev_next ((P.positive i).trans_eq hh.symm)).1
  rw [P.revisit i _ (P.inside i x) y,P.right,hh] at he
  rw [A.to_point,← he,← A.previous_return,P.recover]

/-- A common collision count.
Every return word contributes at least one collision. -/
theorem prev_word (u : A.I) (v : A.J) (U : ℝ) (w : List ι) :
    let B := P.data u v U
    ∃ n : ℕ, w.length ≤ n ∧ ∀ (x : A.first.support) (y : A.J),
      R.prev^[n] (A.point (x.val,B.prefix w y)) = A.point ((B.back w x).val,y) := by
  intro B
  induction w with
  | nil => exact ⟨0,le_rfl,fun _ _ => rfl⟩
  | cons i w ih =>
    obtain ⟨n,hn,h⟩ := ih
    refine ⟨n + P.n i,Nat.add_le_add hn (P.positive i),fun x y => ?_⟩
    change R.prev^[n + P.n i] (A.point (x.val,P.e i (B.prefix w y))) = _
    rw [Function.iterate_add_apply,P.prev_branch]
    exact h (P.inv i x) y

/-- Uniform physical contraction.
Apply Q2 once at the total collision count. -/
theorem physical (u : A.I) (v : A.J) (U : ℝ) (h : A.Q2 γ L) (hγ : 0 < γ)
    (hL : 1 ≤ L) : Contact.Contracts (P.data u v U) A.plaqueDist L (exp (-γ)) := by
  refine ⟨zero_le_one.trans hL,(exp_pos _).le,exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ),?_⟩
  intro w x z y
  obtain ⟨n,hn,he⟩ := P.prev_word u v U w
  unfold Block.plaqueDist
  rw [← he x,← he z,A.to_point,A.to_point]
  refine (le_add_of_nonneg_right (abs_nonneg _)).trans
    (((h.2 _ _ _).2 n).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg))
  rw [← exp_nat_mul,mul_comm (w.length : ℝ)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hn) (neg_nonpos.mpr hγ.le)))
    (zero_le_one.trans hL)

end Flows.Billiards3D.Section.Branches

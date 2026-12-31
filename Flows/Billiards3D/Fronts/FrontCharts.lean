import Flows.Billiards3D.Fronts.FrontClock

/-! # Inverse charts on the collision section -/

open Billiard3D MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
variable {T : Table} {P : Params} {w : WParams} {k : ℕ} {C B : ℝ}
  {ℓ m : StdPair} {G : Coll}

/-- Constants for the projected charts. Both estimates use
the same section metric as the Hölder seminorm. -/
structure Charts (T : Table) (P : Params) (L : ℝ) : Prop where
  one : 1 ≤ L
  bounds : ∀ ℓ, T.IsPair P ℓ → ∀ u ∈ ℓ.D, ∀ v ∈ ℓ.D,
    let d := ‖T.xf P.sf ℓ.toStdGraph u - T.xf P.sf ℓ.toStdGraph v‖
    |height T P ℓ u - height T P ℓ v| ≤ L * ‖u-v‖ ∧
    ‖u-v‖ ≤ L * d ∧ d ≤ L * ‖u-v‖

/-- Charts. -/
theorem charts (hT : T.Adm P) : ∃ L, Charts T P L := by
  obtain ⟨L,hL,h⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  refine ⟨L,hL,fun ℓ hℓ u hu v hv => ?_⟩
  obtain ⟨k₁,k₂,k₃⟩ := h P ℓ rfl rfl rfl hT hℓ u hu v hv
  rw [inv_mul_le_iff₀ (by linarith : 0 < L)] at k₂
  exact ⟨by simpa [height] using k₁,k₂,k₃⟩

variable {L : ℝ}

/-- Section. -/
theorem Charts.section (c : Charts T P L) (h : T.IsPair P ℓ) {u v}
    (hu : u ∈ ℓ.D) (hv : v ∈ ℓ.D) :
    let d := ‖T.xf P.sf ℓ.toStdGraph u - T.xf P.sf ℓ.toStdGraph v‖
    |height T P ℓ u - height T P ℓ v| ≤ L^2 * d ∧ d ≤ L * (2 * P.δ) := by
  obtain ⟨k₁,k₂,k₃⟩ := c.bounds ℓ h u hu v hv
  have hL := zero_le_one.trans c.one
  exact ⟨k₁.trans (by rw [sq,mul_assoc]; exact mul_le_mul_of_nonneg_left k₂ hL),
    k₃.trans (mul_le_mul_of_nonneg_left ((ℓ.norm_sub_le_norm_pos_sub v u).trans
      (h.std.isGen.graph.norm_pos_sub_lt hu hv).le) hL)⟩

/-- Contraction factor on a branch. -/
def contraction (P : Params) (L : ℝ) (n : ℕ) :=
  P.Kf * P.νs P.a ^ n * (2 * L)

/-- Inverse. -/
theorem Charts.inverse (c : Charts T P L) (hm : T.IsPair P m)
    {n : ℕ} {Y} (hy : T.BackTo P n Y ℓ m) {u v} (hu : u ∈ m.D) (hv : v ∈ m.D) :
    ‖T.xf P.sf ℓ.toStdGraph (Y u) - T.xf P.sf ℓ.toStdGraph (Y v)‖ ≤
      contraction P L n * ‖T.xf P.sf m.toStdGraph u - T.xf P.sf m.toStdGraph v‖ := by
  have h := (hy u hu).2.2.2 v hv 0 (Nat.zero_le _)
  simp only [Function.iterate_zero_apply,Nat.sub_zero] at h
  unfold contraction
  rw [mul_assoc (P.Kf * _), mul_assoc 2]
  have hν := P.νs_pos P.a_pos
  have hk := zero_le_one.trans P.one_le_Kf
  apply h.trans
  exact mul_le_mul_of_nonneg_left (((hm.std.isGen.graph.smallLeaf P.a_pos.le).norm_pos_sub_le
    hv hu).trans (mul_le_mul_of_nonneg_left (c.bounds m hm u hu v hv).2.1 (by norm_num)))
    (mul_nonneg hk (pow_nonneg hν.le n))

end Flows.Billiards3D.Front

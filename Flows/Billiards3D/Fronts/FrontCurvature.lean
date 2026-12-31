import Billiard3D.Coupling.FlatPairsCore

/-! # Lipschitz curvature of the children of a standard pair -/

open Billiard3D MeasureTheory Set
noncomputable section
namespace Flows.Billiards3D.Front
variable {T : Table} {P : Params} {ℓ m : StdPair} {t L : ℝ}

/-- Curvature control in position.
The estimate uses ambient differences of the extended operators. -/
def Lip (L : ℝ) (ℓ : StdPair) :=
  ∀ u ∈ ℓ.D, ∀ v ∈ ℓ.D, ‖ℓ.B u - ℓ.B v‖ ≤ L * ‖ℓ.pos u - ℓ.pos v‖

/-- For Lemma 22.1. One step.
Retain the difference of the parent curvatures for both types
of children, with a collision or without one. -/
theorem lip_step (hT : T.Adm P) (h : T.IsChild P ℓ t m) (hm : P.IsGenStdPairOf T m)
    (hl : 0 ≤ L) (hb : Lip L ℓ) :
    Lip (P.νs P.a * L + T.Ccurv P.toTableConst P.b) m := by
  obtain ⟨i,z,D,st,sub⟩ := h.exists_starStep hT
  intro u hu v hv
  obtain ⟨x,hx,ex⟩ := sub u hu
  obtain ⟨y,hy,ey⟩ := sub v hv
  have dx : T.imPos ℓ.toStdGraph t x = m.pos u := (congrArg Prod.fst ex).symm
  have dy : T.imPos ℓ.toStdGraph t y = m.pos v := (congrArg Prod.fst ey).symm
  have dist := (Table.separation_star st.const st.gen st.small₀ st.step st.star).2 y hy x hx
  rw [dx,dy] at dist
  have bd := (hb x (st.subset hx) y (st.subset hy)).trans (mul_le_mul_of_nonneg_left dist hl)
  rw [← mul_assoc,mul_comm L] at bd
  have hc := T.Ccurv_nonneg (c := P.toTableConst) P.b_pos
  have hν := P.νs_pos P.a_pos
  rw [add_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  change ‖(m.B u : E3 →ₗ[ℝ] E3) w - (m.B v : E3 →ₗ[ℝ] E3) w‖ ≤ _
  rcases (st.star.dichotomy st.const st.gen st.small₀ st.step).2 with free | col
  · rw [st.child_free hm sub hu hx ex free,st.child_free hm sub hv hy ey free]
    have hx' := st.subset hx
    have hy' := st.subset hy
    have g := st.gen.graph
    have k := opN_Uop_sub_le (Y := (ℓ.B x : E3 →ₗ[ℝ] E3)) (Y' := (ℓ.B y : E3 →ₗ[ℝ] E3))
      st.t_nonneg st.t_nonneg (g.B_nonneg' P.a_pos.le hx') (g.B_nonneg' P.a_pos.le hy')
      (StdGraph.B_symm (g.contDiffAt_of_mem hy')) (inv_pos.mpr P.b_pos).le
      (g.norm_B_apply_le P.a_pos.le hx') (g.norm_B_apply_le P.a_pos.le hy')
    rw [sub_self,abs_zero,mul_zero,add_zero] at k
    have e : opN ((ℓ.B x : E3 →ₗ[ℝ] E3) - (ℓ.B y : E3 →ₗ[ℝ] E3)) ≤ ‖ℓ.B x - ℓ.B y‖ :=
      opN_le (norm_nonneg _) fun a => (ℓ.B x - ℓ.B y).le_opNorm a
    exact (norm_apply_le_opN (Uop t (ℓ.B x : E3 →ₗ[ℝ] E3) -
      Uop t (ℓ.B y : E3 →ₗ[ℝ] E3)) w).trans (mul_le_mul_of_nonneg_right
        (k.trans (e.trans (bd.trans (le_add_of_nonneg_right
          (mul_nonneg hc (norm_nonneg _)))))) (norm_nonneg _))
  · obtain ⟨px,ax⟩ := st.child_col hm sub hu hx ex (col x hx)
    obtain ⟨py,ay⟩ := st.child_col hm sub hv hy ey (col y hy)
    rw [ax.curv,ay.curv,px.tau1_eq,py.tau1_eq]
    have sep := st.sep hx hy
    rw [dx,dy] at sep
    exact (px.norm_curv_sub_le P.a_pos.le st.gen.graph st.const py
      (by rw [dx,dy]) sep w).trans (mul_le_mul_of_nonneg_right (add_le_add_left bd _) (norm_nonneg _))

/-- An invariant curvature bound on descendants. -/
theorem lip_invariant (hT : T.Adm P) (hl : 0 ≤ L)
    (hc : P.νs P.a * L + T.Ccurv P.toTableConst P.b ≤ L)
    (h : T.Descends P ℓ t m) (hm : P.IsGenStdPairOf T m) (hb : Lip L ℓ) : Lip L m := by
  induction h with
  | refl => exact hb
  | child _ step ih =>
    exact fun u hu v hv => (lip_step hT step hm hl (ih step.gen) u hu v hv).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

/-- Lemma 22.1 (Persistence of Lipschitz curvature).
The contraction and the additive term are fixed before the choice
of the parent, the child and the parent curvature bound. -/
theorem lip_curvature (ha : T.Adm P) :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 ∧ 0 ≤ C ∧
      ∀ {ℓ m : StdPair} {t L : ℝ}, T.IsChild P ℓ t m → P.IsGenStdPairOf T m →
        0 ≤ L → Lip L ℓ → Lip (ν * L + C) m :=
  ⟨_,_,P.νs_pos P.a_pos,P.νs_lt_one P.a_pos,T.Ccurv_nonneg (c := P.toTableConst) P.b_pos,
    fun h hm hl hb => lip_step ha h hm hl hb⟩

end Flows.Billiards3D.Front

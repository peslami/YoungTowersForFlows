import Flows.Billiards3D.Transport.PartsJacobian
import Flows.Billiards3D.Fronts.FrontCurvature

/-! # Log distortion in the position after the collision -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular.Jacobian
open Reflection
variable {T : Table} {P : Params} {κ : ℝ}
  {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ x y : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {W : StdGraph}

/-- Variation of collision data in the outgoing position. -/
theorem data_lip (st : T.StarStep P ℓ t i z Ds)
    {L : ℝ} (hl : 0 ≤ L) (hb : Lip L ℓ)
    (hit : ∀ x ∈ Ds, T.ColPt P.toTableConst ℓ.toStdGraph t i z x)
    (hx : x ∈ Ds) (hy : y ∈ Ds) :
    |T.cosAt ℓ.toStdGraph i z x - T.cosAt ℓ.toStdGraph i z y| ≤ T.Cgap P.toTableConst P.b *
      ‖T.imPos ℓ.toStdGraph t x - T.imPos ℓ.toStdGraph t y‖ ∧
    ‖data T ℓ.toStdGraph t i z x - data T ℓ.toStdGraph t i z y‖ ≤
      (T.Cgap P.toTableConst P.b + P.b⁻¹ + L) *
        ‖T.imPos ℓ.toStdGraph t x - T.imPos ℓ.toStdGraph t y‖ := by
  have sep := (Table.separation_star st.const st.gen st.small₀ st.step st.star).2 y hy x hx
  have sep := sep.trans (mul_le_of_le_one_left (norm_nonneg _) (P.νs_lt_one P.a_pos).le)
  obtain ⟨hτ,hcos,hn,_⟩ := (hit _ hx).gaps st.const P.a_pos.le st.gen.graph
    (hit _ hy) rfl sep
  refine ⟨hcos,?_⟩
  have hv := Table.norm_vel_sub_le_inv P.a_pos.le st.gen.graph (st.subset hx) (st.subset hy)
  have hc := T.Cgap_nonneg (c := P.toTableConst) P.b_pos
  have h0 := inv_pos.mpr P.b_pos
  have h1 := hv.trans (mul_le_mul_of_nonneg_left sep h0.le)
  have h2 := (hb x (st.subset hx) y (st.subset hy)).trans (mul_le_mul_of_nonneg_left sep hl)
  simp only [data,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,
    sub_sub_sub_cancel_left,abs_sub_comm (T.tauAt _ _ _ y),max_le_iff]
  exact ⟨⟨hn.trans (by gcongr; linarith),h1.trans (by gcongr; linarith),
    hτ.trans (by gcongr; linarith),hτ.trans (by gcongr; linarith)⟩,h2.trans (by gcongr; linarith)⟩

/-- Logarithm with a common lower bound. -/
theorem log_gap {c a b : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a-b|/c := by
  have h {x y : ℝ} (hx : c ≤ x) (hy : c ≤ y) : Real.log x - Real.log y ≤ |x-y|/c := by
    have hx' := hc.trans_le hx
    have hy' := hc.trans_le hy
    rw [← Real.log_div hx'.ne' hy'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx' hy')).trans ?_
    rw [show x/y-1 = (x-y)/y by rw [sub_div,div_self hy'.ne']]
    exact (div_le_div_of_nonneg_right (le_abs_self _) hy'.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hc hy)
  exact abs_sub_le_iff.mpr ⟨h ha hb, by rw [abs_sub_comm a b]; exact h hb ha⟩

end Flows.Billiards3D.Front.Angular.Jacobian

import Flows.Billiards3D.Transport.PartsFree
import Flows.Billiards3D.Transport.PartsDistortion

/-! # Uniform inverse distortion on a free step -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular.Jacobian
open Reflection
variable {T : Table} {P : Params} {κ : ℝ}
  {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ x y : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {W : StdGraph}

/-- Free flight does not cost an inverse cosine. -/
theorem free_distortion (P : Params) {L : ℝ} (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : Table} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
      {Ds : Set E2} {ξ x y : E2} {R : E3 ≃ₗᵢ[ℝ] E3},
      T.StarStep P ℓ t i z Ds → Lip L ℓ → ξ ∈ Ds → x ∈ Ds → y ∈ Ds →
      R e3 = T.imVel ℓ.toStdGraph t ξ → (∀ u ∈ Ds, ¬ T.ColBy (ℓ.phase u) t) →
      |inverseLog T ℓ t R ξ x - inverseLog T ℓ t R ξ y| ≤
        C * ‖T.imPos ℓ.toStdGraph t x - T.imPos ℓ.toStdGraph t y‖ := by
  obtain ⟨A,ha,h⟩ := bounded_variation (frames_compact P)
    (f := freeLog) (fun _ hu => (free_smooth hu).of_le (by simp))
  have hb := inv_pos.mpr P.b_pos
  refine ⟨A*(P.b⁻¹+L),by positivity,?_⟩
  intro T ℓ t i z Ds ξ x y R st hL hξ hx hy hR hfree
  obtain ⟨h₁,e₁⟩ := free_log st hξ hx hR hfree
  obtain ⟨h₂,e₂⟩ := free_log st hξ hy hR hfree
  rw [e₁,e₂,← Real.norm_eq_abs,mul_assoc]
  apply (h _ h₁ _ h₂).trans
  apply mul_le_mul_of_nonneg_left _ ha
  have sep := (Table.separation_star st.const st.gen st.small₀ st.step st.star).2 y hy x hx
  have hs := sep.trans (mul_le_of_le_one_left (norm_nonneg _) (P.νs_lt_one P.a_pos).le)
  have hv := Table.norm_vel_sub_le_inv P.a_pos.le st.gen.graph (st.subset hx) (st.subset hy)
  have h₃ := hv.trans (mul_le_mul (le_add_of_nonneg_right hl) hs (norm_nonneg _)
    (add_nonneg hb.le hl))
  have h₄ := (hL _ (st.subset hx) _ (st.subset hy)).trans
    (mul_le_mul (le_add_of_nonneg_left hb.le) hs (norm_nonneg _) (add_nonneg hb.le hl))
  simp only [freeFrame,Flight.state,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    sub_self,norm_zero,neg_sub_neg,norm_sub_rev (ℓ.vel y),max_le_iff]
  have h₅ := (norm_nonneg _).trans h₃
  repeat' first | exact h₃ | exact h₄ | exact h₅ | apply And.intro

end Flows.Billiards3D.Front.Angular.Jacobian

import Flows.Billiards3D.Landing.DiskSumHeir

/-! # Smoothing on a prescribed centered plane -/

open Billiard3D MeasureTheory Set Metric Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Motion

variable {T : Table} {hT : T.FiniteHorizon} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
  {z : E2} {m ψ : E2 → ℝ} {κ : ℝ → ℝ} {G : Phase T → ℝ} {δ e C L B t : ℝ}

/-- For Lemma 22.6. Density for every centered plane.
The same plane may be used in the partition and in the rotation comparison.
Only the selected disk itself is required for this density bound. -/
theorem smoothed_on_plane {P : Params} {h K C : ℝ} (ha : T.Adm P) (hT : T.FiniteHorizon)
    (hr : room P h) (hk : 0 ≤ K) (hc : 0 < C) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧
    ∀ ℓ, Recent T P ℓ → Lip K ℓ → ∀ F : Plane, Centered P ℓ F h →
      ∀ z δ e, 0 < δ → δ ≤ ε → 0 < e → e ≤ ε → ball z δ ⊆ domain F ℓ →
      ∀ m ψ κ, Kernels z δ e C m ψ κ →
      Smoothed hT F (delay F ℓ h) (grad F ℓ) z m ψ κ (B/(δ*e)^6) := by
  obtain ⟨L,hL,hreg⟩ := regular P h hk
  obtain ⟨η,hη,hclear⟩ := margins ha hr.1 hr.2.1
  have hh : 0 ≤ h/2 := by linarith [hr.1]
  obtain ⟨d,hpos,hd',hs⟩ := uniform_width hL hh
  have hm := ENNReal.toReal_pos (mass_bounds hT).1 (mass_bounds hT).2
  have hs' := P.sf_pos
  refine ⟨min d (min η P.sf),(mass T).toReal * (10*(1+(h/2+1))*(2*(1+L)*C^3)),
    by positivity,by positivity,?_⟩
  intro ℓ hℓ hl F hF z δ e hδ hd he he' hu m ψ κ hkernel
  have hd₁ := hd.trans (min_le_left _ _)
  have hd₂ := hd.trans ((min_le_right _ _).trans (min_le_right _ _))
  have he₁ := he'.trans (min_le_left _ _)
  have he₂ := he'.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨i,w,hpatch⟩ := hℓ.patches ha hr.2.1 hF (hreg ℓ F hF hl)
  have H := hpatch z δ hu
  refine smoothed F hT hc hδ he (hd₁.trans hd') (he₁.trans hd') hkernel hL hh
    H.regular H.early (hs δ e hd₁ he₁) ?_
  intro u hx a hA t ht j y
  obtain ⟨q,r,hq,hp,hw,hQ⟩ := H.contact u hx
  have hv : ‖u-z‖ ≤ 1 := by rw [← dist_eq_norm]; linarith [(mem_ball.mp hx).le]
  have hgap := hclear i w q (velocity F (grad F ℓ) 0 u) F (delay F ℓ h) (grad F ℓ) a z u r
    hq (unit F (inside (H.regular.small u hx) (a:=0) (by norm_num))).1 hp hw (H.early _ hx)
    hv (H.regular.small _ hx) hQ rfl (hA.trans he₂)
  have ht' : t ∈ Icc (-P.sf) (2*P.sf) := by constructor <;> linarith [abs_le.mp ht]
  exact (lt_add_of_pos_right _ hη).trans_le (hgap.2.2.1 t ht' j y)

end Flows.Billiards3D.Front.Rotation

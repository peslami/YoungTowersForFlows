import Flows.Billiards3D.Transport.PartsGap

/-! # Log distortion in the position after the collision -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular.Jacobian
open Reflection
variable {T : Table} {P : Params} {κ : ℝ}
  {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ x y : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {W : StdGraph}

/-- One collision above an arbitrary incidence threshold.
The constant is independent of the chart, flight, lift and threshold. -/
theorem collision_distortion (T : Table) (P : Params) {L : ℝ} (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
      {Ds : Set E2} {ξ x y : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {σ : ℝ},
      T.StarStep P ℓ t i z Ds → Lip L ℓ → ξ ∈ Ds → x ∈ Ds → y ∈ Ds →
      R e3 = T.imVel ℓ.toStdGraph t ξ → (∀ u ∈ Ds, T.ColBy (ℓ.phase u) t) →
      σ ∈ Ioc (0:ℝ) 1 → σ ≤ T.cosAt ℓ.toStdGraph i z x → σ ≤ T.cosAt ℓ.toStdGraph i z y →
      |inverseLog T ℓ t R ξ x - inverseLog T ℓ t R ξ y| ≤
        C/σ * ‖T.imPos ℓ.toStdGraph t x - T.imPos ℓ.toStdGraph t y‖ := by
  choose A _ h using fun i => bounded_variation (frames_compact P)
    (f := regLog (T.radius i)⁻¹) (fun _ ha =>
      (regular_smooth (inv_pos.mpr (T.radius_pos i)) ha).of_le (by simp))
  obtain ⟨a,ha⟩ := (Set.finite_range A).bddAbove
  let B := max 0 a
  let G := T.Cgap P.toTableConst P.b
  let H := G + P.b⁻¹ + L
  have hg : 0 ≤ G := T.Cgap_nonneg (c := P.toTableConst) P.b_pos
  have hh : 0 ≤ H := add_nonneg (add_nonneg hg (inv_nonneg.mpr P.b_pos.le)) hl
  have hb : 0 ≤ B := le_max_left _ _
  refine ⟨G+B*H,by positivity,?_⟩
  intro ℓ t i z Ds ξ x y R σ st hL hξ hx hy hR hit hs h₁ h₂
  let d := ‖T.imPos ℓ.toStdGraph t x - T.imPos ℓ.toStdGraph t y‖
  have hd : 0 ≤ d := norm_nonneg _
  have he := st.colPt_all (show ∃ w ∈ Ds, T.ColBy (ℓ.phase w) t from ⟨x,hx,hit x hx⟩)
  obtain ⟨hc,hD⟩ := data_lip st hl hL he hx hy
  have hf : ‖chart T ℓ t i z ξ x - chart T ℓ t i z ξ y‖ ≤ H*d := by
    simpa [chart,Prod.norm_def] using hD
  have hreg := h i _ (chart_mem st hξ hx (he x hx)) _ (chart_mem st hξ hy (he y hy))
  rw [Real.norm_eq_abs] at hreg
  rw [collision_log st hξ hx hR hit,collision_log st hξ hy hR hit,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  have h₃ := (log_gap hs.1 h₁ h₂).trans (div_le_div_of_nonneg_right hc hs.1.le)
  have h₄ := hreg.trans (mul_le_mul ((ha (Set.mem_range_self i)).trans (le_max_right 0 a))
    hf (norm_nonneg _) hb)
  apply (add_le_add h₃ (h₄.trans (le_div_self (by positivity) hs.1 hs.2))).trans
  change G*d/σ+B*(H*d)/σ ≤ (G+B*H)/σ*d
  exact le_of_eq (by ring)

end Flows.Billiards3D.Front.Angular.Jacobian

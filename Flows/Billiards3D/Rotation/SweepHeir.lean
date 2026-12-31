import Flows.Billiards3D.Rotation.SweepScale
import Flows.Billiards3D.Fronts.FrontSpread

/-! # Uniform phase densities on recent heirs -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation




variable {z u u' a a' v v' : E2} {s s' δ e B A L : ℝ}
  {τ : E2 → ℝ} {g : E2 → E2} {k : E2 → E2 → ℝ → ℝ}


local notation "X" => E3 × E3
variable (F : Plane)


open Flows.Framework Motion
variable {T : Table}




/-- One small width for both scales. -/
theorem uniform_width (hl : 0 ≤ L) (ha : 0 ≤ A) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/4 ∧ ∀ δ e : ℝ, δ ≤ d → e ≤ d →
      3*δ+e+(1+A)*(3*(L*δ+e)) < 1/2 := by
  let c := 4+(1+A)*(3*(L+1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨min (1/4) (1/4/c),by positivity,min_le_left _ _,fun δ e hδ he => ?_⟩
  let d := min (1/4) (1/4/c)
  have ht : d*c ≤ 1/4 := (le_div_iff₀ hc).mp (min_le_right _ _)
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hδ hl) he) (show 0 ≤ 1+A by positivity)
  unfold c d at ht
  linarith only [hδ,he,hh,ht]

/-- Regularization of the rotated front.
The width, enlargement and norm constants precede the choice
of the recent heir, the disk center and both scales. -/
theorem smoothed_heir {P : Params} {h K C : ℝ} (hT : T.Adm P)
    (hr : room P h) (hd : P.δ ≤ h/8) (hk : 0 ≤ K) (hc : 0 < C) :
    ∃ R ε B : ℝ, 1 < R ∧ 0 < ε ∧ 0 < B ∧
    ∀ ℓ, Recent T P ℓ → Lip K ℓ → ∃ F : Plane, Centered P ℓ F h ∧
      ∀ z δ e, 0 < δ → δ ≤ ε → 0 < e → e ≤ ε → ball z (R*δ) ⊆ domain F ℓ →
      ∀ m ψ κ, Kernels z δ e C m ψ κ →
      Smoothed hT.const.finiteHorizon F (delay F ℓ h) (grad F ℓ) z m ψ κ (B/(δ*e)^6) := by
  obtain ⟨R,ε,_,_,hR,hε,_,_,H⟩ := rotated_heir hT hr hd hk
  obtain ⟨L,hL,hreg⟩ := regular P h hk
  have hh : 0 ≤ h/2 := by linarith [hr.1]
  obtain ⟨d,hpos,hd',hs⟩ := uniform_width hL hh
  have hm := ENNReal.toReal_pos (mass_bounds hT.const.finiteHorizon).1
    (mass_bounds hT.const.finiteHorizon).2
  have hs' := P.sf_pos
  refine ⟨R,min d (min ε P.sf),
    (mass T).toReal * (10*(1+(h/2+1))*(2*(1+L)*C^3)),hR,by positivity,by positivity,?_⟩
  intro ℓ hℓ hl
  obtain ⟨F,i,w,hF,hp⟩ := H ℓ hℓ hl
  refine ⟨F,hF,?_⟩
  intro z δ e hδ hd he he' hu m ψ κ hkernel
  obtain ⟨h₁,h₂,h₃⟩ := (show δ ≤ d ∧ δ ≤ ε ∧ δ ≤ P.sf by simpa only [le_min_iff] using hd)
  obtain ⟨h₄,h₅,_⟩ := (show e ≤ d ∧ e ≤ ε ∧ e ≤ P.sf by simpa only [le_min_iff] using he')
  have hb : ball z δ ⊆ domain F ℓ :=
    (ball_subset_ball (le_mul_of_one_le_left hδ.le hR.le)).trans hu
  refine smoothed F hT.const.finiteHorizon hc hδ he (h₁.trans hd') (h₄.trans hd')
    hkernel hL hh (hreg _ _ hF hl _ hb (convex_ball _ _))
    (fun u hx => (hF.flight (inv_mem (hb hx)).1).2) (hs δ e h₁ h₄) ?_
  intro u hx a ha t ht j y
  have hgap := (hp z a δ hδ h₂ (ha.trans h₅) hu).2 u hx
  have ht' : t ∈ Icc (-P.sf) (2*P.sf) := by constructor <;> linarith [abs_le.mp ht]
  have hv := hgap.1 t ht' j y
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hε) hv

end Flows.Billiards3D.Front.Rotation

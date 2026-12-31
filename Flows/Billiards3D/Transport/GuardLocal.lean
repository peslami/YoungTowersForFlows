import Flows.Billiards3D.Transport.GuardLoss

/-! # Uniform local finiteness on the unit velocity shell -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

/-- Reach. -/
def reach (P : Params) := 3*P.κ⁻¹ + 2*P.τmax + P.sf + 4

/-- Reach pos. -/
theorem reach_pos (P : Params) : 0 < reach P := by
  have := P.κ_pos
  have := P.sf_pos
  have := P.τmax_pos
  unfold reach; positivity

/-- Center bound. -/
theorem center_bound (hT : T.Adm P) (hp : ‖x.2‖ ≤ 2) (hσ : 0 < σ)
    (hu : σ ≤ 1/2) {b : BallId T} (hh : factor T P σ b x ≠ 1) :
    ‖x.1 - T.ctr b.1 b.2‖ ≤ reach P - 1 := by
  obtain ⟨h1,h2,h3⟩ := removed hσ hh
  let o := T.ctr b.1 b.2
  have hm : ‖tanPerp o x‖ ≤ T.radius b.1+1 := by
    unfold tanH at h1
    have ha := (abs_lt.mp h1).2
    unfold o
    nlinarith [T.radius_pos b.1]
  have eq : x.1-o = tanPerp o x + tanS o x • x.2 := by rw [tanPerp,sub_add_cancel]
  change ‖x.1-o‖ ≤ _
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (abs_nonneg _))).trans
  unfold reach o at *
  rcases le_total 0 (tanS (T.ctr b.1 b.2) x) with h|h
  · rw [abs_of_nonneg h]; linarith [hT.const.radius_le b.1,P.τmax_pos,P.sf_pos,T.radius_pos b.1]
  · rw [abs_of_nonpos h]; linarith [hT.const.radius_le b.1,P.sf_pos]

/-- A common finite list in a neighborhood, uniform over all widths. -/
theorem local_list (hT : T.Adm P) :
    ∃ N : ℕ, ∀ x : Phase, ‖x.2‖ = 1 →
      ∃ S : Finset (BallId T), S.card ≤ N ∧ ∀ σ ∈ Ioc (0:ℝ) (1/2),
        globalCut T P σ =ᶠ[𝓝 x] cut P σ S := by
  obtain ⟨N,hN⟩ := T.exists_card_near (reach P)
  refine ⟨N,fun x hx => ?_⟩
  obtain ⟨S,hS,hs⟩ := hN x.1
  refine ⟨S,hS,fun σ hσ => ?_⟩
  filter_upwards [ball_mem_nhds x zero_lt_one] with y hy
  rw [mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff] at hy
  apply globalCut_eq
  intro b hb
  have hp : ‖y.2‖ ≤ 2 := by
    have := norm_sub_norm_le y.2 x.2
    rw [Prod.snd_sub] at hy
    linarith [hy.2]
  apply hs
  have hd := center_bound hT hp hσ.1 hσ.2 hb
  refine (norm_sub_le_norm_sub_add_norm_sub x.1 y.1 _).trans ?_
  rw [norm_sub_rev x.1]
  have hh : ‖y.1-x.1‖ < 1 := hy.1
  linarith

/-- Smooth ambient cutoff at every physical state. -/
theorem global_smooth (hT : T.Adm P) (hp : ‖x.2‖ = 1) (hσ : σ ∈ Ioc (0:ℝ) (1/2)) :
    ContDiffAt ℝ ∞ (globalCut T P σ) x := by
  obtain ⟨_,h⟩ := local_list hT
  obtain ⟨S,_,hs⟩ := h x hp
  exact (cut_smooth P σ S).contDiffAt.congr_of_eventuallyEq (hs _ hσ)

end Flows.Billiards3D.Front.Guard

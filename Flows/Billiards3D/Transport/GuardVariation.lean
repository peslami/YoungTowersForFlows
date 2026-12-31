import Flows.Billiards3D.Transport.GuardDerivative

/-! # Uniform derivatives of the global cutoff -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

variable {R d e θ C : ℝ} {q p : ℝ → E3} {v : ℝ → ℝ} {dq dp : E3} {dv u M L : ℝ}

/-- A neighborhood using only centers within a bounded distance. -/
theorem bounded_list (hT : T.Adm P) :
    ∃ N : ℕ, ∀ x : Phase, ‖x.2‖ = 1 →
      ∃ S : Finset (BallId T), S.card ≤ N ∧
        (∀ b ∈ S, ‖x.1-T.ctr b.1 b.2‖ ≤ reach P) ∧ ∀ σ ∈ Ioc (0:ℝ) (1/2),
        globalCut T P σ =ᶠ[𝓝 x] cut P σ S := by
  obtain ⟨N,h⟩ := local_list hT
  refine ⟨N,fun x hx => ?_⟩
  obtain ⟨S,hS,hs⟩ := h x hx
  let F := S.filter fun b => ‖x.1-T.ctr b.1 b.2‖ ≤ reach P
  refine ⟨F,(Finset.card_filter_le _ _).trans hS,fun _ hb => (Finset.mem_filter.mp hb).2,?_⟩
  intro σ hσ
  apply (hs _ hσ).trans
  filter_upwards [ball_mem_nhds x zero_lt_one] with y hy
  rw [mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff] at hy
  symm
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro b hb hne
  by_contra hh
  have hp : ‖y.2‖ ≤ 2 := by
    have := norm_sub_norm_le y.2 x.2
    rw [Prod.snd_sub] at hy
    linarith [hy.2]
  apply hne
  refine Finset.mem_filter.mpr ⟨hb,?_⟩
  have hd := center_bound hT hp hσ.1 hσ.2 hh
  refine (norm_sub_le_norm_sub_add_norm_sub x.1 y.1 _).trans ?_
  rw [norm_sub_rev x.1]
  have hh' : ‖y.1-x.1‖ < 1 := hy.1
  linarith

/-- Derivative along a shifted family of unit-speed rays.
The longitudinal variation may be as large as the reciprocal width. -/
theorem global_deriv (hT : T.Adm P) {U : ℝ} (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ L u dv : ℝ} {q p : ℝ → E3} {v : ℝ → ℝ} {dq dp : E3},
      σ ∈ Ioc (0:ℝ) (1/2) → (∀ t, ‖p t‖ = 1) → HasDerivAt q dq u →
      HasDerivAt p dp u → HasDerivAt v dv u → ‖dq‖ ≤ L → ‖dp‖ ≤ L →
      |dv| ≤ L/σ → |v u| ≤ U →
      let f := fun t => globalCut T P σ (flow0 (v t) (q t,p t))
      DifferentiableAt ℝ f u ∧ |deriv f u| ≤ C*L/σ := by
  obtain ⟨M,hm,h⟩ := cut_deriv T P
  obtain ⟨N,hN⟩ := bounded_list hT
  let D := reach P + U
  have hd : 0 ≤ D := add_nonneg (reach_pos P).le hU
  let A := 2*(D+D*(D+1))+(D+2)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨N*M*A,by positivity,?_⟩
  intro σ L u dv q p v dq dp hσ hp hq hdp hv h₁ h₂ h₃ h₄ f
  let X := fun t => flow0 (v t) (q t,p t)
  obtain ⟨S,hs,hl,he⟩ := hN (X u) (hp u)
  have hx : ContinuousAt X u :=
    (hq.continuousAt.add (hv.continuousAt.smul hdp.continuousAt)).prodMk_nhds hdp.continuousAt
  have hf : f =ᶠ[𝓝 u] fun t => cut P σ S (X t) := (he σ hσ).comp_tendsto hx
  have hr (b) (hb : b ∈ S) : ‖q u-T.ctr b.1 b.2‖ ≤ D := by
    have he' : ‖(X u).1-q u‖ ≤ U := by
      simp only [X,flow0,add_sub_cancel_left,norm_smul,hp,mul_one,Real.norm_eq_abs]
      exact h₄
    rw [norm_sub_rev] at he'
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add he' (hl b hb)).trans_eq (add_comm _ _))
  obtain ⟨h₅,h₆⟩ := h S hσ.1 (by linarith [hσ.2]) hd hp hq hdp hv h₁ h₂ h₃ hr
  refine ⟨h₅.congr_of_eventuallyEq hf,?_⟩
  rw [hf.deriv_eq]
  have hL := (norm_nonneg _).trans h₁
  apply h₆.trans
  apply div_le_div_of_nonneg_right _ hσ.1.le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hm) ha) hL)
  unfold A
  ring

end Flows.Billiards3D.Front.Guard

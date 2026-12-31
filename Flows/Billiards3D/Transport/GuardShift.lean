import Flows.Billiards3D.Transport.GuardVariation

/-! # Derivatives of the cutoff at the shifted section -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

variable {R d e θ C : ℝ} {q p : ℝ → E3} {v : ℝ → ℝ} {dq dp : E3} {dv u M L : ℝ}

/-- Width pos. -/
theorem width_pos (hd : 0 < d) (he : 0 < e) (hθ : 0 < θ) (k : ℕ) :
    0 < width d e θ k := by unfold width; positivity

/-- Width le. -/
theorem width_le (hd : 0 < d) (he : 0 < e) (hθ : θ ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    width d e θ k ≤ width d e θ 0 ∧ width d e θ (k+1) ≤ width d e θ k := by
  have hp := width_pos hd he hθ.1 k
  rw [width,width,width,pow_zero,mul_one,pow_succ,← mul_assoc]
  exact ⟨mul_le_of_le_one_right (Real.sqrt_nonneg _) (pow_le_one₀ hθ.1.le hθ.2.le),
    mul_le_of_le_one_right hp.le hθ.2.le⟩

/-- Previous width. -/
theorem previous_width (hd : 0 < d) (he : 0 < e) (ht : θ ∈ Ioo (0:ℝ) 1)
    (h0 : width d e θ 0 ≤ C^2) (hc : 0 ≤ C) (k : ℕ) :
    width d e θ (k+1) ≤ C*Real.sqrt (width d e θ k) := by
  have h1 := width_pos hd he ht.1 k
  have h2 := ((width_le hd he ht k).1.trans h0)
  refine (width_le hd he ht k).2.trans ?_
  have h3 := Real.sqrt_le_iff.mpr ⟨hc,h2⟩
  exact le_trans (Real.mul_self_sqrt h1.le).ge
    (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _))

/-- A retained impact controls the following shift. -/
theorem width_control (hT : T.Adm P) (hd : 0 < d) (he : 0 < e) (ht : θ ∈ Ioo (0:ℝ) 1)
    (h0 : width d e θ 0 ≤ P.κ^2) (k : ℕ) (hp : ‖x.2‖ = 1)
    {i : Fin T.k} {z : Fin 3 → ℤ} (j : Hit (T.ctr i z) (T.radius i) x)
    (hj : j.τ ≤ P.τmax) (hc : globalCut T P (width d e θ k) x ≠ 0) :
    width d e θ (k+1) ≤ -⟪x.2,j.normal⟫ := by
  have hk : P.κ ≤ (T.radius i)⁻¹ := (le_inv_comm₀ P.κ_pos (T.radius_pos i)).mpr
    (hT.const.radius_le i)
  exact (previous_width hd he ht h0 P.κ_pos.le k).trans
    ((mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _)).trans
      (incidence (width_pos hd he ht.1 _) hp j hj hc).2)

/-- Cutoff derivative with variable preceding contact time. -/
theorem shifted_derivative (hT : T.Adm P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ L u r : ℝ} {q p : ℝ → E3}
      {dq dp o : E3} (j : Hit o r (q u,-p u)), 0 < r → σ ∈ Ioc (0:ℝ) (1/2) →
      σ ≤ -⟪-p u,j.normal⟫ → j.τ ≤ P.τmax → (∀ t, ‖p t‖ = 1) →
      HasDerivAt q dq u → HasDerivAt p dp u → ‖dq‖ ≤ L → ‖dp‖ ≤ L →
      let f := fun t => globalCut T P σ (flow0 (P.sf-colTime o r (q t,-p t)) (q t,p t))
      DifferentiableAt ℝ f u ∧ |deriv f u| ≤ C*L/σ := by
  obtain ⟨M,hm,h⟩ := global_deriv hT (add_nonneg P.sf_pos.le P.τmax_pos.le)
  have hτ := P.τmax_pos
  refine ⟨M*(1+P.τmax),by positivity,?_⟩
  intro σ L u r q p dq dp o j hr hσ hi ht hp hq hv h1 h2 f
  obtain ⟨w,hw,hw'⟩ := return_shift (s := P.sf) j hr hσ.1 hi ht hq hv h1 h2
  have hL : L ≤ (1+P.τmax)*L := le_mul_of_one_le_left ((norm_nonneg _).trans h1)
    (le_add_of_nonneg_right P.τmax_pos.le)
  have hs : |P.sf-colTime o r (q u,-p u)| ≤ P.sf+P.τmax := by
    have hn : ⟪-p u,j.normal⟫ < 0 := by linarith [hσ.1]
    rw [← j.τ_eq_colTime hr (j.colDisc_pos hr hn).2,abs_le]
    constructor <;> linarith [j.τ_nonneg,P.sf_pos]
  rw [mul_assoc]
  exact h hσ hp hq hv hw (h1.trans hL) (h2.trans hL) hw' hs

end Flows.Billiards3D.Front.Guard

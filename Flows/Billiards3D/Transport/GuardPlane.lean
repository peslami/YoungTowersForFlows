import Flows.Billiards3D.Transport.GuardLoss

/-! # Grazing at the first tilted plane -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table Gradient Collision
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

variable {ξ : E2} {i : Fin T.k} {z : Fin 3 → ℤ}

/-- Gradient at a forward tangency of an initial front. -/
theorem initial_gradient (hp : P.IsStdPairOf T ℓ) (hξ : ξ ∈ ℓ.D)
    (hσ : 2*σ ≤ 3/4*T.rmin^2)
    (he : |tanH (T.ctr i z) (T.radius i) (ℓ.phase ξ)| ≤ 2*σ)
    (hu : tanS (T.ctr i z) (ℓ.phase ξ) ≤ 0) :
    T.massm P.toTableConst ≤ ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖ := by
  have hv : ‖(ℓ.phase ξ).2‖ = 1 := ℓ.norm_vel ξ
  have hw := (norm_tanPerp_le_tanW (B := (ℓ.B ξ : E3 →ₗ[ℝ] E3)) hv
    (fun _ h => hp.isGen.graph.B_nonneg P.a_pos.le hξ h) hu).2
  have hg := two_mul_impactW_le (T := T) (i := i) (z := z) (hp.isGen.graph.contDiffAt_of_mem hξ)
  have h₁ : T.radius i/2 ≤ ‖tanPerp (T.ctr i z) (ℓ.phase ξ)‖ := by
    apply norm_tanPerp_ge (he.trans _)
    linarith [pow_le_pow_left₀ T.rmin_pos.le (T.rmin_le i) 2]
  change _ ≤ ‖T.impactW ℓ.toStdGraph i z ξ‖ at hw
  have hn : P.sf/(2*P.τmax) ≤ 1 := by
    rw [div_le_one (by have := P.τmax_pos; positivity)]
    linarith [P.sf_lt_τmin,P.τmin_le,P.τmax_pos]
  exact (mul_le_of_le_one_left T.rmin_pos.le hn).trans (by linarith [T.rmin_le i])

/-- A bounded shift from the graph to the initial plane. -/
theorem plane_local (hT : T.Adm P) {t : ℝ} (ht : |t| ≤ P.sf)
    (hv : ‖x.2‖ = 1) (hσ : σ ∈ Ioc (0:ℝ) (1/2)) {b : BallId T}
    (hb : factor T P σ b (flow0 t x) ≠ 1)
    (ha : 2*P.sf < -tanS (T.ctr b.1 b.2) (flow0 t x)) :
    ‖x.1 - T.ctr b.1 b.2‖ ≤ radius P.toTableConst-1 ∧
    |tanH (T.ctr b.1 b.2) (T.radius b.1) x| ≤ 2*σ ∧ tanS (T.ctr b.1 b.2) x ≤ 0 := by
  obtain ⟨he,_,hl⟩ := removed hσ.1 hb
  rw [tanH_flow0 hv] at he
  rw [tanS_flow0 hv] at hl ha
  have hr := T.radius_pos b.1
  have hsf := P.sf_pos
  have hτ := P.τmax_pos
  have hn : tanS (T.ctr b.1 b.2) x ≤ 0 := by linarith [(abs_le.mp ht).1]
  refine ⟨?_,he.le,hn⟩
  have hy : ‖tanPerp (T.ctr b.1 b.2) x‖ ≤ T.radius b.1 + 1 := by
    unfold tanH at he
    nlinarith [(abs_lt.mp he).2,hσ.2]
  have eq : x.1 - T.ctr b.1 b.2 =
      tanPerp (T.ctr b.1 b.2) x + tanS (T.ctr b.1 b.2) x • x.2 := by
    rw [tanPerp,sub_add_cancel]
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_nonpos hn,Collision.radius]
  linarith [hT.const.radius_le b.1,(abs_le.mp ht).2]

end Flows.Billiards3D.Front.Guard

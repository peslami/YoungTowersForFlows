import Flows.Billiards3D.Transport.EndLocalContact

/-! # Recovery of the shifted section clock -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.EndLocal
open Motion
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x y : X} {σ L t s r : ℝ}
  {hT : T.FiniteHorizon} {g : Phase T → ℝ} {initial : Bool}

open Smoothing
local notation "J" => (E3 × E3) × ℝ
variable {a b c : J} {τ R : ℝ} {o : E3}

/-- Uniform clock constant for both sections. -/
def duration (T : Table) (P : Params) := 4 + clockCost (radius P)/speed T

/-- The clock constant dominates the plane bound. -/
theorem duration_le (T : Table) (P : Params) : 4 ≤ duration T P := by
  have := speed_pos T
  have := P.sf_pos
  have := P.τmax_pos
  have := P.κ_pos
  unfold duration clockCost heightCost radius depth
  exact le_add_of_nonneg_right (by positivity)

/-- Converting the signed contact bound to a clock estimate. -/
theorem duration_bound (T : Table) (P : Params) (hs : σ ∈ Ioc (0:ℝ) (1/2))
    {d : ℝ} (hd : 0 ≤ d) :
    clockCost (radius P)*d/(speed T*σ) ≤ duration T P*d/σ := by
  rw [show clockCost (radius P)*d/(speed T*σ) = clockCost (radius P)/speed T*d/σ by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)) hd) hs.1.le

variable {i : Fin T.k} {z : Fin 3 → ℤ}

/-- Previous impact in reference coordinates. -/
theorem old (ha : T.Adm P) (hs : σ ∈ Ioc (0:ℝ) (1/2))
    (ht : |a.2-τ| ≤ 1) (hp : previous P a.1 ∈ T.MPos)
    (hc : σ ≤ ⟪a.1.2,T.nrm (previous P a.1).1⟫)
    (hz : ‖(previous P a.1).1-T.ctr i z‖ = T.radius i) :
    let x := Smoothing.chart τ a
    let u := a.2 + -P.sf - τ
    ‖x.2‖ = 1 ∧ ‖x.1-T.ctr i z‖ ≤ radius P ∧
      ‖x.1+u • x.2-T.ctr i z‖ = T.radius i ∧ speed T*σ ≤ u+tanS (T.ctr i z) x := by
  have h : ‖a.1.1 + -P.sf • a.1.2-T.ctr i z‖ = T.radius i := by
    simpa [previous,sub_eq_add_neg] using hz
  have hn : ‖a.1.2‖ = 1 := hp.1
  refine ⟨hn,near ha hn ht ⟨le_refl _,by linarith [P.sf_pos,P.τmax_pos]⟩ h,?_,?_⟩
  · exact (congrArg (fun y => ‖y-T.ctr i z‖) (point a τ (-P.sf))).trans h
  rw [root_eq hn]
  rw [nrm_eq hz,real_inner_smul_right,le_inv_mul_iff₀ (T.radius_pos _)] at hc
  rw [neg_smul,← sub_eq_add_neg]
  exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (T.rmin_le i)) hs.1.le).trans hc

/-- Common previous obstacle in a neighborhood. -/
theorem previous_label (ha : T.Adm P) (hp : previous P a.1 ∈ T.MPos) :
    ∃ i z, ∀ᶠ b : J in 𝓝 a, previous P b.1 ∈ T.MPos →
      ‖(previous P b.1).1-T.ctr i z‖ = T.radius i := by
  obtain ⟨_,i,z,he,_⟩ := hp
  refine ⟨i,z,?_⟩
  have hc : Continuous (fun b : J => ‖(previous P b.1).1-T.ctr i z‖) := by
    unfold previous
    fun_prop
  filter_upwards [hc.continuousAt.eventually
    (gt_mem_nhds (show ‖(previous P a.1).1-T.ctr i z‖ < T.radius i+P.τmin by
      rw [he]; exact lt_add_of_pos_right _ P.τmin_pos))] with b hb
  rintro ⟨_,j,w,hh,_⟩
  by_cases h : (j,w) = (i,z)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact hh
  exact ((ha.const.sep.far hh h).not_gt hb).elim

end Flows.Billiards3D.Front.EndLocal

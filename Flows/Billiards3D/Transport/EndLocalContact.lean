import Flows.Billiards3D.Transport.EndLocalSlice

/-! # Lifting transverse impacts to the flight chart -/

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

/-- Uniform distance to a contacted center. -/
def depth (P : Params) := P.τmax + P.sf + 1

/-- Uniform radius around a contacted center. -/
def radius (P : Params) := depth P + P.κ⁻¹

/-- Transverse scale for unnormalized normals. -/
def speed (T : Table) := min 1 T.rmin

/-- Positive transverse scale. -/
theorem speed_pos (T : Table) : 0 < speed T := lt_min one_pos T.rmin_pos

/-- Upper and lower bounds for the transverse scale. -/
theorem speed_range (T : Table) (hs : σ ∈ Ioc (0:ℝ) (1/2)) :
    speed T * σ ∈ Ioc (0:ℝ) 1 :=
  ⟨mul_pos (speed_pos T) hs.1,(mul_le_of_le_one_left hs.1.le (min_le_left _ _)).trans
    (by linarith [hs.2])⟩

/-- Reading a contact at signed time r in the chart. -/
theorem point (a : J) (τ r : ℝ) :
    (Smoothing.chart τ a).1 + (a.2+r-τ) • a.1.2 = a.1.1 + r • a.1.2 := by
  simp only [Smoothing.chart]
  module

/-- An impacted center lies in range. -/
theorem near (ha : T.Adm P) {i : Fin T.k} {z : Fin 3 → ℤ}
    (hp : ‖a.1.2‖ = 1) (hs : |a.2-τ| ≤ 1)
    (hr : r ∈ Icc (-P.sf) P.τmax) (he : ‖a.1.1 + r • a.1.2-T.ctr i z‖ = T.radius i) :
    ‖(Smoothing.chart τ a).1-T.ctr i z‖ ≤ radius P := by
  have ht := abs_le.mpr (show -(P.sf+P.τmax) ≤ r ∧ r ≤ P.sf+P.τmax by
    constructor <;> linarith [hr.1,hr.2,P.sf_pos,P.τmax_pos])
  have hh := norm_sub_le_norm_sub_add_norm_sub a.1.1 (a.1.1+r • a.1.2) (T.ctr i z)
  rw [he,norm_sub_rev a.1.1 (a.1.1+_),add_sub_cancel_left,norm_smul,Real.norm_eq_abs,hp,mul_one] at hh
  unfold radius depth
  rw [show P.τmax+P.sf+1+P.κ⁻¹ = P.τmax+P.sf+P.κ⁻¹+1 by ring]
  exact reach hp (by linarith [ha.const.radius_le i]) hs

/-- Longitudinal coordinate at a contact. -/
theorem root_eq (hp : ‖a.1.2‖ = 1) (τ r : ℝ) (o : E3) :
    a.2+r-τ + tanS o (Smoothing.chart τ a) = ⟪a.1.2,a.1.1+r • a.1.2-o⟫ := by
  rw [radial (x := Smoothing.chart τ a) hp]
  exact congrArg (fun y => ⟪a.1.2,y-o⟫) (point a τ r)

end Flows.Billiards3D.Front.EndLocal

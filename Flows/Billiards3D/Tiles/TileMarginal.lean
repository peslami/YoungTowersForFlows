import Flows.Billiards3D.Tiles.TileCancel

/-! # TileMarginal -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {C : ℝ}

/-- Evaluate a normalized restriction on a measurable subset. -/
theorem normalized {X : Type} [MeasurableSpace X] {μ : Measure X}
    {I V : Set X} (hv : MeasurableSet V) (hs : V ⊆ I) :
    ((μ I)⁻¹ • μ.restrict I).real V = μ.real V / μ.real I := by
  rw [measureReal_def,smul_apply,smul_eq_mul,Measure.restrict_apply hv,
    inter_eq_left.mpr hs,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]
  rfl

variable {I I' : Set A.I} {J J' : Set A.J} {c D q : ℝ}

/-- Relative product estimates for a subsquare in
the first plane give the same estimates for the normalized
future marginal up to the two density factors. -/
theorem future (h : A.Q1 H C) (hc : 1 ≤ C) (hp : 0 ≤ c) (hd : 0 ≤ D)
    (hq : 0 ≤ q) (hi : MeasurableSet I) (hj : MeasurableSet J)
    (hi' : MeasurableSet I') (hs : I' ⊆ I) (hm : 0 < A.mass.real (I ×ˢ J))
    (hb : A.mass.real (I' ×ˢ J) ∈ Icc (c*q*A.mass.real (I ×ˢ J)) (D*q*A.mass.real (I ×ˢ J))) :
    0 < A.first.real I ∧ ((A.first I)⁻¹ • A.first.restrict I).real I' ∈
      Icc (c / C^2 * q) (D * C^2 * q) := by
  rw [normalized hi' hs]
  exact cancel hc measureReal_nonneg measureReal_nonneg hm hq hp hd
    (product_bound h hc hi hj) (product_bound h hc hi' hj) hb

/-- The corresponding normalized past marginal. -/
theorem past (h : A.Q1 H C) (hc : 1 ≤ C) (hp : 0 ≤ c) (hd : 0 ≤ D)
    (hq : 0 ≤ q) (hi : MeasurableSet I) (hj : MeasurableSet J)
    (hj' : MeasurableSet J') (hs : J' ⊆ J) (hm : 0 < A.mass.real (I ×ˢ J))
    (hb : A.mass.real (I ×ˢ J') ∈ Icc (c*q*A.mass.real (I ×ˢ J)) (D*q*A.mass.real (I ×ˢ J))) :
    0 < A.second.real J ∧ ((A.second J)⁻¹ • A.second.restrict J).real J' ∈
      Icc (c / C^2 * q) (D * C^2 * q) := by
  rw [normalized hj' hs]
  have h₁ := product_bound h hc hi hj
  have h₂ := product_bound h hc hi hj'
  rw [mul_comm (A.first.real I)] at h₁ h₂
  exact cancel hc measureReal_nonneg measureReal_nonneg hm hq hp hd h₁ h₂ hb

end Flows.Billiards3D.Section.Tiles

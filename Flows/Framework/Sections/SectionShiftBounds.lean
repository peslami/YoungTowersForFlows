module

public import Flows.Framework.Sections.SectionAssumptions

/-! # A common exponent for the section estimates -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical
noncomputable section
namespace Flows.Framework
variable {S X Y : Type*} [MeasurableSpace S]

namespace SectionAgreement
variable {A : SectionAgreement S}

namespace Product
variable {D : A.Product X Y} {f : S → S} {n : ℕ}
    {x z u w : X} {y v y' v' : Y}
variable [MeasurableSpace X] [MeasurableSpace Y] {i : ℕ × ℕ}
    {μ : Measure S} {ν : Measure X} {m : Measure Y}
open Filter Topology
open scoped ENNReal
variable {M : Type*} [MeasurableSpace M] [MetricSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S} {g : S → S} {lam C K L ζ : ℝ}
variable [MetricSpace X] [MetricSpace Y]
namespace TowerData
variable (t : D.TowerData P μ ν m)

/-- Distance on an unstable plaque. The common depth
is computed before restricting to the support. -/
theorem distance (t : D.TowerData P μ ν m) (x z : X) (y : Y) :
    dist (P.embed (D.point (x,y))) (P.embed (D.point (z,y))) ≤ t.C * dist x z :=
  t.rates.lipschitz (u := fun x z =>
    dist (P.embed (D.point (x,y))) (P.embed (D.point (z,y))))
    (zero_le_one.trans t.constant) (fun _ => dist_self _)
    (fun x z n h => t.near y x z n (h y)) x z

/-- Stable offset along an unstable plaque. Its
reference past is the same at both futures. -/
theorem stable_offset (t : D.TowerData P μ ν m) (x z : X) (y v : Y) :
    |roofSum P.f P.τ (D.point (x,y)) (D.point (x,v)) -
     roofSum P.f P.τ (D.point (z,y)) (D.point (z,v))| ≤ t.C * dist x z :=
  t.rates.lipschitz (u := fun x z =>
    |roofSum P.f P.τ (D.point (x,y)) (D.point (x,v)) -
     roofSum P.f P.τ (D.point (z,y)) (D.point (z,v))|)
    (zero_le_one.trans t.constant) (fun _ => by simp)
    (fun x z n h => t.stable y v x z n (h y)) x z

variable [BorelSpace X] [BorelSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    [SecondCountableTopology X]

/-- Relative height. Additivity cancels the
unstable reference. The backward displacement is bounded using the
physical distance on a single unstable plaque. -/
theorem shift_bound (w : ν.support) (v : Y) (x z : ν.support) (y : Y) :
    |(t.origins w v).shift x y - (t.origins w v).shift z y| ≤
      (t.C+t.C*t.C)*dist x z := by
  let H := t.origins w v
  have h₁ : |H.A (x,y)-H.A (z,y)| ≤ t.C * dist x z := t.stable_offset x z v y
  have h₂ : |H.u y z x| ≤ t.C*t.C*dist x z :=
    (t.backward y z x).trans (by
      rw [mul_assoc,dist_comm x z]
      exact mul_le_mul_of_nonneg_left (t.distance z x y) (zero_le_one.trans t.constant))
  change |(H.A (x,y) - H.U (x,y)) - (H.A (z,y) - H.U (z,y))| ≤ _
  have he : H.U (x,y)-H.U (z,y) = H.u y z x := by
    unfold Alignment.U
    linarith only [H.unstable_add y H.x₀ z x]
  rw [sub_sub_sub_comm,he,add_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

omit [BorelSpace X] [BorelSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    [SecondCountableTopology X] in
/-- Unit-scale powers. The time and distance
estimates can all use the smaller of the given exponent and one. -/
theorem power {a : ℝ} (h : 0 ≤ a) (hu : a ≤ 1) (t : D.TowerData P μ ν m) :
    a ≤ a^(min t.ζ 1) ∧ a^t.ζ ≤ a^(min t.ζ 1) := by
  constructor
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge_of_imp h hu
      (min_le_right t.ζ 1) (fun _ he => by linarith)
  exact Real.rpow_le_rpow_of_exponent_ge_of_imp h hu
    (min_le_left _ _) (fun _ he => (t.exponent.ne' he).elim)

end TowerData
end Product
end SectionAgreement
end Flows.Framework

module

public import Flows.Framework.ReturnMaps.FutureSupport
public import Flows.Framework.InvariantDensity.InvariantDensity

/-! # Quotient distortion in the new metric

The exponential rate for the variation of the logarithmic Jacobian
can differ from the roof variation rate. Reducing the exponent
accommodates both in the same separation metric.
-/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
open Tower Past
variable {S X ι M : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S}
namespace MapSection
variable {D : MapSection P X ι} {C α : ℝ}
open scoped ENNReal
variable [Countable ι] [MeasurableSingletonClass ι] {μ : Measure X} {q : ι → X → ℝ}

/-- Choice of exponent. An exponential cylinder
bound gives a Hölder estimate with exponent at most one. -/
theorem cylinder_exponent {r β : ℝ} (hr : 0 < r) (hr' : r < 1) (hb : 0 < β) (hb' : β < 1) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧ β ≤ r ^ ζ := by
  refine ⟨min 1 (Real.logb r β),lt_min zero_lt_one
    (Real.logb_pos_of_base_lt_one hr hr' hb hb'),min_le_left _ _,?_⟩
  exact (Real.rpow_logb hr hr'.ne hb).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge hr hr'.le (min_le_right _ _))

variable [TopologicalSpace ι] [DiscreteTopology ι] [StandardBorelSpace X]
    {β K ζ lam : ℝ}
namespace QuotientLaw
variable (g : QuotientLaw D μ q) (hi : Injective D.labels) (h : Variation D C α)
include g

/-- Logarithmic Hölder estimate. The metric
converts a bound along common cylinders into the distortion
hypothesis with the chosen exponent and contraction factor. -/
theorem distortion (H : Alignment D.rectangle) (hK : 0 ≤ K)
    (hq : ∀ i x z n, D.common x z n → |Real.log (q i x) - Real.log (q i z)| ≤ K * β ^ n)
    (hb : 0 < β) (hz : 0 < ζ) (he : β ≤ Real.sqrt α ^ ζ)
    (hl : Real.sqrt α ≤ lam) (hs : lam < 1) :
    let _ := h.futureMetric hi
    Past.Distortion (branches H) q lam ζ K := by
  intro metricX
  refine ⟨(h.future_coordinate hi).2.2.2,g.positive,(Real.sqrt_pos.mpr h.positive).trans_le hl,
    hs,hz,hK,fun i x z => (h.inverse_contract hi i x z).trans
      (mul_le_mul_of_nonneg_right hl dist_nonneg),?_⟩
  intro i x z
  by_cases hx : x = z
  · subst z
    simp [Real.zero_rpow hz.ne']
  let n := PiNat.firstDiff (D.labels x) (D.labels z)
  have hn : D.common x z n := fun _ hj => PiNat.apply_eq_of_lt_firstDiff hj
  rw [h.distance hi hx,← Real.rpow_natCast_mul (Real.sqrt_nonneg α),mul_comm (n : ℝ),
    Real.rpow_mul_natCast (Real.sqrt_nonneg α)]
  exact (hq i x z n hn).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le he n) hK)

end QuotientLaw
end MapSection
end Flows.Framework

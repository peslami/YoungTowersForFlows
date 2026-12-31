module

public import Flows.Framework.ReturnMaps.FutureLabels

/-! # The future distance for the suspension construction

Two distinct futures have distance equal to the square root of
the roof variation rate raised to the length of their maximal
common cylinder.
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
open Topology
variable [TopologicalSpace ι] [DiscreteTopology ι]
namespace Variation
variable (h : Variation D C α) (hi : Injective D.labels)

/-- Future metric. Using the square root
absorbs the loss from splitting the stable alignment series. -/
@[instance_reducible] noncomputable def futureMetric : MetricSpace X :=
  separation.metric hi (Real.sqrt_pos.mpr h.positive)
    (Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using h.strict))

/-- Borel future. The new metric gives the original
measurable sets and a Borel copy inside the completion. -/
theorem future_coordinate [StandardBorelSpace X] [Countable ι] [MeasurableSingletonClass ι] :
    let _ := h.futureMetric hi
    BorelCoordinate X :=
  separation.coordinate D.measurable_labels hi (Real.sqrt_pos.mpr h.positive)
    (Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using h.strict))

/-- Exact distance. The first differing label
comes just after the maximal common cylinder. -/
theorem distance {x z : X} (hx : x ≠ z) :
    let _ := h.futureMetric hi
    dist x z = Real.sqrt α ^ PiNat.firstDiff (D.labels x) (D.labels z) := by
  change separation D.labels (Real.sqrt α) x z = _
  rw [separation,ite_eq_right (hi.ne hx)]

/-- Inverse contraction. A common inverse branch
adds one common departure. -/
theorem inverse_contract (i : ι) (x z : X) :
    let _ := h.futureMetric hi
    dist (D.pre i x) (D.pre i z) ≤ Real.sqrt α * dist x z := by
  intro metricX
  by_cases hx : x = z
  · simp [hx]
  rw [h.distance hi hx,← pow_succ']
  exact separation.le_pow (Real.sqrt_pos.mpr h.positive)
    ((Real.sqrt_lt' zero_lt_one).mpr (by simpa using h.strict))
    (show D.labels (D.pre i x) ∈ PiNat.cylinder (D.labels (D.pre i z)) _ from
      D.common_pre (fun _ hj => PiNat.apply_eq_of_lt_firstDiff
        (x := D.labels x) (y := D.labels z) hj) i)

/-- Lipschitz shift. The cylinder bound becomes
a uniform Lipschitz estimate in the new metric. -/
theorem shift_lipschitz [Countable ι] [MeasurableSingletonClass ι]
    (x₀ : X) (y₀ : ℕ → ι) (a : ℝ) (x z : X) (y : ℕ → ι) :
    let _ := h.futureMetric hi
    |(h.alignment x₀ y₀ a).shift x y - (h.alignment x₀ y₀ a).shift z y| ≤
      5 * C * (1-α)⁻¹ * dist x z := by
  intro metricX
  by_cases hx : x = z
  · simp [hx]
  rw [h.distance hi hx]
  exact h.shift_difference (fun _ hj => PiNat.apply_eq_of_lt_firstDiff
    (x := D.labels x) (y := D.labels z) hj) y x₀ y₀ a

end Variation
end MapSection
end Flows.Framework

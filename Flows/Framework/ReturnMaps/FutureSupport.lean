module

public import Flows.Framework.ReturnMaps.QuotientStrips

/-! # Support of the future measure in the separation metric

Every neighborhood of a future contains all the points agreeing
with it for sufficiently many returns. Each such cylinder has
positive reference measure.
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
namespace QuotientLaw
variable [StandardBorelSpace X] (g : QuotientLaw D μ q) (hi : Injective D.labels)
include g hi

/-- Positive cylinders. A cylinder of length zero
is the whole space. Pulling a longer cylinder back by its first
inverse branch gives the cylinder for the remaining labels. -/
theorem cylinder_mass (x : X) (n : ℕ) :
    μ (D.labels ⁻¹' PiNat.cylinder (D.labels x) n) ≠ 0 := by
  induction n generalizing x with
  | zero => simp [g.mass]
  | succ n ih =>
    intro hn
    have he := g.null_pre hi (D.label x)
      (D.measurable_labels (measurable_cylinder _ _)) hn
    apply ih (D.F x)
    refine measure_mono_null ?_ he
    intro z hz
    change D.labels (D.pre (D.label x) z) ∈ PiNat.cylinder (D.labels x) (n+1)
    rw [D.labels_pre]
    rintro (_ | j) hj
    · rfl
    · exact hz j (Nat.lt_of_succ_lt_succ hj)

/-- Full support. No density assumption on the
set of itineraries in the full shift is necessary. -/
theorem support [TopologicalSpace ι] [DiscreteTopology ι] (h : Variation D C α) :
    let _ := h.futureMetric hi
    μ.IsOpenPosMeasure := by
  intro metricX
  constructor
  rintro s hs ⟨x,hx⟩
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hs x hx
  have hr : Real.sqrt α < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using h.strict)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε hr
  intro hz
  apply g.cylinder_mass hi x n
  refine measure_mono_null ?_ hz
  intro y hy
  apply he
  exact (separation.le_pow (Real.sqrt_pos.mpr h.positive) hr
    (show D.labels y ∈ PiNat.cylinder (D.labels x) n from hy)).trans_lt hn

end QuotientLaw
end MapSection
end Flows.Framework

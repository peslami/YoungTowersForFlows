module

public import Flows.Framework.Cancellation.StableBox

/-! # Absorption of the partial box average -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
open ProbabilityTheory
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}

/-- Square integrable sections.
At almost every future and height the profile belongs to
the square integrable space of the conditional past measure. -/
theorem square_sections (hu : V.SquareProfile U) :
    ∀ᵐ p ∂T.ν.prod (volume : Measure ℝ), MemLp (fun y => U (p.1,y) p.2) 2 (V.E.K p.1) := by
  filter_upwards [(V.integral_stableMean (U := fun z s => U z s ^ 2) hu.2).1] with p hp
  have hm : Measurable (fun y => U (p.1,y) p.2) :=
    hu.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hp

/-- Absorption at stable heights.
Both sections are integrable against the normalized past measure,
so their integrals agree by preservation on the boxes. -/
theorem stableBox_absorb (h : Boxes.Geometry ν μ Z weights C α r B)
    (hu : V.SquareProfile U) :
    uncurry (V.stableMean (V.stableBox B U)) =ᵐ[T.ν.prod volume] uncurry (V.stableMean U) := by
  let _ := h.countable.to_subtype
  filter_upwards [V.square_sections hu, V.square_sections (V.stableBox_square h hu).1]
    with p hf hg
  let _ : IsFiniteMeasure (V.E.K p.1) := ⟨by rw [V.E.normalized]; exact ENNReal.one_lt_top⟩
  exact (h.sectionMean (V.E.K p.1) p.1 (fun y => U (p.1,y) p.2)).integral_eq
    (hf.integrable (by norm_num)) (hg.integrable (by norm_num))

/-- Partial average in unstable coordinates.
Convert the input to stable heights for integration, then subtract
the shift at the output point to restore the unstable origin. -/
def partialAverage (B : Boxes.Data X (ℕ → ι)) (U : X × (ℕ → ι) → ℝ → ℝ)
    (p : X × (ℕ → ι)) (s : ℝ) :=
  V.stableBox B (V.stableCoordinates U) p (s-T.B.shift p.1 (V.π p.2))

/-- Conversion of the partial average.
The output translation cancels the shift at the same point. -/
theorem coordinates_partial :
    V.stableCoordinates (V.partialAverage B U) = V.stableBox B (V.stableCoordinates U) := by
  funext p s
  simp [stableCoordinates,partialAverage]

/-- Inverse translation.
Returning to unstable heights preserves the product measure. -/
theorem unstable_coordinates_preserve :
    MeasurePreserving (fun z : (X × (ℕ → ι)) × ℝ =>
      (z.1,z.2-T.B.shift z.1.1 (V.π z.1.2))) (V.E.m.prod volume) (V.E.m.prod volume) := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  exact (MeasurePreserving.id V.E.m).skew_product
    (g := fun p s => s-T.B.shift p.1 (V.π p.2))
    (measurable_snd.sub (T.shift.comp ((measurable_fst.comp measurable_fst).prodMk
      (V.measurable.comp (measurable_snd.comp measurable_fst)))))
    (Eventually.of_forall fun p =>
      (measurePreserving_sub_right volume (T.B.shift p.1 (V.π p.2))).map_eq)

/-- Absorption of the box average.
The operator with unstable input and output preserves square
integrability and disappears under the full stable average. -/
theorem partial_preserves (h : Boxes.Geometry ν μ Z weights C α r B) :
    V.PreservesAverage (V.partialAverage B) := by
  intro U hu
  have hp := V.stable_coordinates_preserve
  have hs : V.SquareProfile (V.stableCoordinates U) :=
    ⟨hu.1.comp hp.measurable,hp.integrable_comp_of_integrable hu.2⟩
  have hg := (V.stableBox_square h hs).1
  have hq := V.unstable_coordinates_preserve
  refine ⟨⟨hg.1.comp hq.measurable,hq.integrable_comp_of_integrable hg.2⟩,?_⟩
  unfold fullAverage
  rw [V.coordinates_partial]
  exact V.stableBox_absorb h hs

/-- Iterated absorption for the box family.
After the initial returns, insert the partial average after
each further return and then take the full average. -/
theorem iterate_partial (h : Boxes.Geometry ν μ Z weights C α r B)
    (hu : V.SquareProfile U) (n i : ℕ) :
    let W := (fun F => V.partialAverage B (V.transported F 1))^[i] (V.transported U n)
    V.SquareProfile W ∧ uncurry (V.fullAverage W) =ᵐ[T.ν.prod volume]
      uncurry (V.stableTransfer (i+n) (V.fullAverage U)) :=
  V.iterate_average (V.partial_preserves h) hu n i

end
end Flows.Framework.YoungStructure.Realization

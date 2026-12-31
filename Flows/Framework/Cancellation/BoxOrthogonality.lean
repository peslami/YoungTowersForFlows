module

public import Flows.Framework.Cancellation.BoxAbsorption

/-! # Weighted orthogonality for averaging on boxes -/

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

/-- Orthogonality at unstable heights.
Pass to stable coordinates to apply section orthogonality
and use the translation invariance of the height integral. -/
theorem partial_orthogonal (h : Boxes.Geometry ν μ Z weights C α r B)
    (hu : V.SquareProfile U) :
    (∫ z, uncurry (V.partialAverage B U) z * (uncurry U z - uncurry (V.partialAverage B U) z)
      ∂V.E.m.prod volume) = 0 := by
  let _ := h.countable.to_subtype
  let G := V.partialAverage B U
  have hg : V.SquareProfile G := (V.partial_preserves h U hu).1
  have hf := (memLp_two_iff_integrable_sq hu.1.aestronglyMeasurable).mpr hu.2
  have hk := (memLp_two_iff_integrable_sq hg.1.aestronglyMeasurable).mpr hg.2
  let R := fun p s => G p s * (U p s - G p s)
  have hi : Integrable (uncurry R) (V.E.m.prod volume) := hk.integrable_mul (hf.sub hk)
  have hp := V.stable_coordinates_preserve
  have he := integral_map hp.measurable.aemeasurable
    (hi.aestronglyMeasurable.mono_measure hp.map_eq.le)
  rw [hp.map_eq] at he
  have hs : V.SquareProfile (V.stableCoordinates U) :=
    ⟨hu.1.comp hp.measurable,hp.integrable_comp_of_integrable hu.2⟩
  have ht := (V.integral_stableMean (U := V.stableCoordinates R)
    (hp.integrable_comp_of_integrable hi)).2.2
  refine he.trans (ht.symm.trans ?_)
  rw [← integral_zero (μ := T.ν.prod (volume : Measure ℝ)) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [V.square_sections hs, V.square_sections (V.stableBox_square h hs).1]
    with p hu' hg'
  let _ : IsFiniteMeasure (V.E.K p.1) := ⟨by rw [V.E.normalized]; exact ENNReal.one_lt_top⟩
  change (∫ y, V.stableCoordinates (V.partialAverage B U) (p.1,y) p.2 *
    (V.stableCoordinates U (p.1,y) p.2 -
      V.stableCoordinates (V.partialAverage B U) (p.1,y) p.2) ∂V.E.K p.1) = 0
  rw [V.coordinates_partial]
  exact ((h.sectionMean (V.E.K p.1) p.1
    (fun y => V.stableCoordinates U (p.1,y) p.2)).orthogonal hu' hg').2

/-- Future multipliers.
A factor depending only on the fixed future passes through
the integral on every box and the uncovered term. -/
theorem partial_mul (b : X → ℝ) :
    V.partialAverage B (fun p s => b p.1 * U p s) =
      fun p s => b p.1 * V.partialAverage B U p s := by
  funext p s
  unfold partialAverage stableBox stableCoordinates Boxes.Data.plaqueMean
  rw [mul_add, ← tsum_mul_left]
  congr 1
  · simp [indicator,mul_ite]
  apply tsum_congr
  intro P
  simp only [integral_const_mul,indicator,mul_ite,mul_zero]

/-- For Lemma 6.1. Weighted orthogonality.
Multiply by the square root of the nonnegative future weight.
The two resulting square integrable profiles represent the
partial average and its residual in the weighted integral. -/
theorem weighted_orthogonal (h : Boxes.Geometry ν μ Z weights C α r B)
    (hm : Measurable (uncurry U)) {b : X → ℝ} (hb : Measurable b) (hn : ∀ x, 0 ≤ b x)
    (hi : Integrable (fun z => b z.1.1 * uncurry U z ^ 2) (V.E.m.prod volume)) :
    let G := uncurry (V.partialAverage B U)
    let R := fun z => uncurry U z - G z
    Integrable (fun z => b z.1.1 * G z ^ 2) (V.E.m.prod volume) ∧
    Integrable (fun z => b z.1.1 * R z ^ 2) (V.E.m.prod volume) ∧
    Integrable (fun z => b z.1.1 * G z * R z) (V.E.m.prod volume) ∧
    (∫ z, b z.1.1 * G z * R z ∂V.E.m.prod volume) = 0 := by
  intro G R
  let a := fun x => Real.sqrt (b x)
  let F := fun (p : X × (ℕ → ι)) s => a p.1 * U p s
  have hf : V.SquareProfile F := by
    refine ⟨((hb.sqrt.comp measurable_fst).comp measurable_fst).mul hm,?_⟩
    simpa only [uncurry,F,a,mul_pow,Real.sq_sqrt (hn _)] using hi
  have hg := (V.partial_preserves h F hf).1
  have hk := (memLp_two_iff_integrable_sq hg.1.aestronglyMeasurable).mpr hg.2
  have hr := ((memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable).mpr hf.2).sub hk
  have eg : uncurry (V.partialAverage B F) = fun z => a z.1.1 * G z := by
    unfold F
    rw [V.partial_mul]
    rfl
  have er : uncurry F - uncurry (V.partialAverage B F) = fun z => a z.1.1 * R z := by
    rw [eg]
    funext z
    exact (mul_sub _ _ _).symm
  have ep : uncurry (V.partialAverage B F) * (uncurry F - uncurry (V.partialAverage B F)) =
      fun z => b z.1.1 * G z * R z := by
    rw [er,eg]
    funext z
    simp only [Pi.mul_apply]
    rw [mul_mul_mul_comm, ← sq, show a z.1.1 ^ 2 = b z.1.1 from Real.sq_sqrt (hn _), mul_assoc]
  refine ⟨?_,?_,ep ▸ hk.integrable_mul hr,?_⟩
  · have ht := hg.2
    rw [eg] at ht
    simpa only [a,mul_pow,Real.sq_sqrt (hn _)] using ht
  · have ht := (memLp_two_iff_integrable_sq hr.aestronglyMeasurable).mp hr
    rw [er] at ht
    simpa only [a,mul_pow,Real.sq_sqrt (hn _)] using ht
  · exact (congrArg (fun f => ∫ z, f z ∂V.E.m.prod volume) ep.symm).trans
      (V.partial_orthogonal h hf)

end
end Flows.Framework.YoungStructure.Realization

module

public import Flows.Framework.Landing.ProfileFamily
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-! # Testing a finite signed measure along the flow -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}

/-- Signed observation. Integrate a bounded
Borel test against the two finite parts of the Jordan decomposition. -/
noncomputable def signedTest (σ : SignedMeasure M) (g : M → ℝ) : ℝ :=
  (∫ x, g x ∂σ.toJordanDecomposition.posPart) -
    ∫ x, g x ∂σ.toJordanDecomposition.negPart

/-- Mass test. The constant test recovers the
signed mass, including after any time translation. -/
theorem signedTest_one (σ : SignedMeasure M) : signedTest σ (fun _ => 1) = σ univ := by
  rw [σ.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]
  simp [signedTest]

/-- Variation bound. The same bound holds at
all times since the test is bounded on the entire phase space. -/
theorem signedTest_bound (σ : SignedMeasure M) {g : M → ℝ} (h : ∀ x, |g x| ≤ 1) :
    |signedTest σ g| ≤ σ.totalVariation.real univ := by
  have hu (μ : Measure M) [IsFiniteMeasure μ] : |∫ x, g x ∂μ| ≤ μ.real univ := by
    rw [← Real.norm_eq_abs]
    simpa using (norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := 1)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x))
  refine (abs_sub _ _).trans ((add_le_add (hu _) (hu _)).trans_eq ?_)
  simp [SignedMeasure.totalVariation,Measure.real,ENNReal.toReal_add,measure_ne_top]

variable [MetricSpace M]

/-- Admissibility of the mass test. The constant
one has zero variation in phase and time. -/
theorem FlowTest.one (ψ : BorelFlow M) : FlowTest ψ 1 (fun _ => 1) where
  constant := le_rfl
  bound _ := by simp
  space _ _ := by simp
  time _ _ := by simp

/-- Integrability of translated tests. Both
Jordan integrals are finite for each admissible test. -/
theorem FlowTest.integrable [BorelSpace M] {g : M → ℝ} (h : FlowTest ψ L g)
    (t : ℝ) (μ : Measure M) [IsFiniteMeasure μ] : Integrable (g ∘ ψ.act t) μ :=
  (integrable_const 1).mono' (h.measurable.comp (ψ.time t)).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h.bound _)

end Flows.Framework

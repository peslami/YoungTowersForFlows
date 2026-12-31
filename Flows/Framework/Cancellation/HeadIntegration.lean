module

public import Flows.Framework.Cancellation.ReturnCoordinates

/-! # Stable averaging after the first inverse branch -/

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

/-- Signed integral on first-symbol cylinders.
Decompose an integrable real function according to the first
symbol. Each cylinder uses the restricted conditional measure. -/
theorem head_integral_real (x : X) {f : (ℕ → ι) → ℝ} (hi : Integrable f (V.E.K x)) :
    (∫ y, f y ∂V.E.K x) =
      ∑' i, ∫ y in {y : ℕ → ι | y 0 = i}, f y ∂V.E.K x := by
  let _ := T.countable
  let _ := T.symbols
  let A (i : ι) := {y : ℕ → ι | y 0 = i}
  have hm (i : ι) : MeasurableSet (A i) :=
    (measurable_pi_apply (X := fun _ : ℕ => ι) 0) (measurableSet_singleton i)
  have hd : Pairwise (Function.onFun Disjoint A) :=
    fun _ _ h => disjoint_left.mpr fun _ hi hj => h (hi.symm.trans hj)
  have hu : (⋃ i, A i) = univ := by ext y; simp [A]
  have ht : IntegrableOn f (⋃ i, A i) (V.E.K x) := by rw [hu,integrableOn_univ]; exact hi
  rw [← integral_iUnion hm hd ht,hu,Measure.restrict_univ]

/-- Removing the first symbol.
At fixed future, evaluate each section on the shifted past.
The branch weight multiplies the integral at the inverse future. -/
theorem split_head (x : X) (F : ι → (ℕ → ι) → ℝ) (hm : ∀ i, Measurable (F i))
    (hi : Integrable (fun y => F (y 0) (tail y)) (V.E.K x)) :
    (∫ y, F (y 0) (tail y) ∂V.E.K x) =
      ∑' i, T.q i x * ∫ y, F i y ∂V.E.K (T.B.inverse i x) := by
  let _ := T.countable
  let _ := T.symbols
  rw [V.head_integral_real x hi]
  refine tsum_congr fun i => ?_
  let _ : Nonempty ι := ⟨i⟩
  have ht := V.E.cylinders.remove_head T.strips.positive x i
  have he := congrArg (fun μ => ∫ y, F i y ∂μ) ht
  rw [integral_map measurable_tail.aemeasurable (hm i).aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal (T.strips.positive i x).le,smul_eq_mul] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [ae_restrict_mem ((measurable_pi_apply (X := fun _ : ℕ => ι) 0)
    (measurableSet_singleton i))] with y hy
  change y 0 = i at hy
  rw [hy]

/-- Averaging the remaining past.
The two integrals agree if the section on each branch is
replaced by its mean at the inverse future. -/
theorem mean_after_head (x : X) (F : ι → (ℕ → ι) → ℝ) (hm : ∀ i, Measurable (F i))
    (hi : Integrable (fun y => F (y 0) (tail y)) (V.E.K x))
    (hj : Integrable (fun y => ∫ z, F (y 0) z ∂V.E.K (T.B.inverse (y 0) x)) (V.E.K x)) :
    (∫ y, F (y 0) (tail y) ∂V.E.K x) =
      ∫ y, (∫ z, F (y 0) z ∂V.E.K (T.B.inverse (y 0) x)) ∂V.E.K x := by
  let G := fun (i : ι) (_ : ℕ → ι) => ∫ z, F i z ∂V.E.K (T.B.inverse i x)
  rw [V.split_head x F hm hi,V.split_head x G (fun _ => measurable_const) hj]
  refine tsum_congr fun i => ?_
  simp [G,integral_const,Measure.real,V.E.normalized]

end
end Flows.Framework.YoungStructure.Realization

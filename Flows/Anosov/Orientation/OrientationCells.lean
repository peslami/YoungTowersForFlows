module

public import Flows.Anosov.Orientation.OrientationPartition

/-! # Entropy of a finite partition -/

@[expose] public section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Cells
variable {M I J : Type} [MeasurableSpace M] [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSingletonClass I] [MeasurableSingletonClass J] [Fintype I] [Fintype J]
    {μ : Measure M} [IsFiniteMeasure μ] {f : M → I} {g : M → J}

/-- Cell mass.
Evaluate the measure of a label class as a real number. -/
def mass (μ : Measure M) (f : M → I) (i : I) : ℝ := μ.real (f ⁻¹' {i})

/-- Partition entropy.
Sum over all labels with zero contribution from null cells. -/
def H (μ : Measure M) (f : M → I) : ℝ :=
  ∑ i, -mass μ f i * log (mass μ f i)

/-- Total mass.
Sum the masses of disjoint label classes covering the space. -/
theorem total (hf : Measurable f) :
    ∑ i, mass μ f i = μ.real univ := by
  unfold mass
  rw [sum_measureReal_preimage_singleton _ (fun i _ => hf (measurableSet_singleton i))]
  simp

/-- Integrability of functions of a label.
Use finiteness of the range and the measure. -/
theorem finite (μ : Measure M) [IsFiniteMeasure μ] (hf : Measurable f) (k : I → ℝ) :
    Integrable (fun x => k (f x)) μ :=
  (show Integrable k (μ.map f) from Integrable.of_finite).comp_measurable hf

/-- Integral over cells.
Weight the value at each label by its cell mass. -/
theorem integral (hf : Measurable f) (k : I → ℝ) :
    (∫ x, k (f x) ∂μ) = ∑ i, mass μ f i * k i := by
  rw [← integral_map hf.aemeasurable (measurable_of_finite k).aestronglyMeasurable,
    integral_fintype (Integrable.of_finite (f := k))]
  simp only [smul_eq_mul,mass,map_measureReal_apply hf (measurableSet_singleton _)]

/-- Integral formula for entropy.
Integrate the negative logarithm of the cell mass. -/
theorem formula (hf : Measurable f) :
    H μ f = ∫ x, -log (mass μ f (f x)) ∂μ := by
  rw [integral hf (fun i => -log (mass μ f i))]
  simp only [H,neg_mul,mul_neg]

omit [MeasurableSingletonClass I] in
/-- Positivity of cell mass almost everywhere.
Discard the finite union of null cells. -/
theorem positive (_hf : Measurable f) :
    ∀ᵐ x ∂μ, 0 < mass μ f (f x) := by
  have he (i : I) : ∀ᵐ x ∂μ, f x = i → 0 < mass μ f i := by
    by_cases hi : 0 < mass μ f i
    · exact Eventually.of_forall fun _ _ => hi
    have hz : μ (f ⁻¹' {i}) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (le_antisymm (le_of_not_gt hi) measureReal_nonneg)
    exact ae_iff.mpr (measure_mono_null (fun x hx => by
      by_contra hh
      exact hx (fun h => (hh h).elim)) hz)
  filter_upwards [ae_all_iff.mpr he] with x hx using hx (f x) rfl

/-- Monotonicity under refinement.
Compare the masses of the nested cells almost everywhere. -/
theorem mono (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x y, g x = g y → f x = f y) : H μ f ≤ H μ g := by
  rw [formula hf,formula hg]
  apply integral_mono_ae (finite μ hf (fun i => -log (mass μ f i)))
    (finite μ hg (fun i => -log (mass μ g i)))
  filter_upwards [positive hg] with x hx
  exact neg_le_neg (log_le_log hx (measureReal_mono (fun y hy => h y x hy)))

end Flows.Anosov.Cells

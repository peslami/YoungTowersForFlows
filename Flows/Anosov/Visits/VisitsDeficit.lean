module

public import Flows.Anosov.Visits.VisitsJacobian

/-! # Deficits for Borel visit functions -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {χ : M → ℝ} {a ε t : ℝ} {x : M}

/-- Visit function.
Require measurability and values between zero and one. -/
structure Visit (χ : M → ℝ) : Prop where
  measurable : Measurable χ
  bounds : ∀ x, χ x ∈ Icc (0:ℝ) 1

/-- Deficit.
Take the supremum over all nonnegative real durations. -/
def deficit (A : Flow M) (χ : M → ℝ) (a : ℝ) (x : M) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ _ : 0 ≤ t, ENNReal.ofReal (a*t - total A χ t x)

/-- Weight.
Allow the exponential weight to be infinite wherever the deficit diverges. -/
def weight (A : Flow M) (χ : M → ℝ) (a ε : ℝ) (x : M) : ℝ≥0∞ :=
  if deficit A χ a x = ∞ then ∞ else ENNReal.ofReal (exp (ε*(deficit A χ a x).toReal))

/-- Interval integrability.
Use the uniform bound along each trajectory. -/
theorem Visit.integrable (h : Visit χ) (A : Flow M) (x : M) (s t : ℝ) :
    IntervalIntegrable (fun u => χ (A.act u x)) volume s t := by
  have hm : Measurable (fun u => χ (A.act u x)) :=
    h.measurable.comp (A.joint.comp (continuous_id.prodMk continuous_const)).measurable
  rw [intervalIntegrable_iff]
  apply (integrableOn_const (C := (1:ℝ)) (by rw [Real.volume_uIoc]; finiteness)).mono'
    hm.aestronglyMeasurable
  exact ae_of_all _ fun u => by
    rw [Real.norm_of_nonneg (h.bounds _).1]
    exact (h.bounds _).2

/-- Additive visit integral.
Concatenate two consecutive intervals. -/
theorem Visit.add (h : Visit χ) (A : Flow M) (s t : ℝ) (x : M) :
    total A χ (s+t) x = total A χ s x + total A χ t (A.act s x) := by
  unfold total
  simp_rw [A.add]
  rw [intervalIntegral.integral_comp_add_right (f := fun u => χ (A.act u x)),
    zero_add,add_comm t s,intervalIntegral.integral_add_adjacent_intervals
      (h.integrable A x _ _) (h.integrable A x _ _)]

omit [BorelSpace M] in
/-- Nonnegativity of visits.
Integrate on a nonnegative interval. -/
theorem Visit.nonneg (h : Visit χ) (A : Flow M) (ht : 0 ≤ t) (x : M) :
    0 ≤ total A χ t x :=
  intervalIntegral.integral_nonneg_of_forall ht fun _ => (h.bounds _).1

omit [MeasurableSpace M] [BorelSpace M] in
/-- Bound at a given duration.
Read a single term of a finite supremum. -/
theorem at_duration (hx : deficit A χ a x ≠ ∞) (ht : 0 ≤ t) :
    a*t-total A χ t x ≤ (deficit A χ a x).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hx).mp
    (le_iSup_of_le t (le_iSup_of_le ht le_rfl))

omit [MeasurableSpace M] [BorelSpace M] in
/-- Bounded deficit.
Use a common upper bound for all durations. -/
theorem finite_bound (h : ∀ t : ℝ, 0 ≤ t → a*t-total A χ t x ≤ B) :
    deficit A χ a x ≠ ∞ ∧ (deficit A χ a x).toReal ≤ B := by
  have he : deficit A χ a x ≤ ENNReal.ofReal B :=
    iSup_le fun t => iSup_le fun ht => ENNReal.ofReal_le_ofReal (h t ht)
  have hb : 0 ≤ B := by simpa [total] using h 0 le_rfl
  exact ⟨(he.trans_lt ENNReal.ofReal_lt_top).ne,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hb)⟩


end Flows.Anosov.Visits

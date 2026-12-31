module

public import Flows.Anosov.Scales.VisitsShiftImages

/-! # Integrating over starting labels -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits.Shift
open Records
variable {ν μ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure μ] {I Z : Set ℝ}
    {d v x C : ℝ} {w : ℝ → ℝ}

/-- Incoming coefficient.
Use the reciprocal mass of the translated interval when it contains the destination. -/
def coefficient (ν : Measure ℝ) (d x v : ℝ) :=
  (interval d x).indicator (fun _ => (ν (interval d x))⁻¹) v

/-- Destination density.
Exchange the order of integration for nonnegative functions. -/
theorem incoming {E : Set ℝ} (hE : MeasurableSet E) :
    (∫⁻ x, slice ν d x E ∂μ) =
    ∫⁻ v in E, ∫⁻ x, coefficient ν d x v ∂μ ∂ν := by
  have ht : Measurable (fun x => ν (interval d x)) := by
    simpa only [univ_inter] using interval_mass (d := d) (ν := ν) MeasurableSet.univ
  have hd : MeasurableSet {p : ℝ × ℝ | p.2 ∈ interval d p.1} :=
    (measurableSet_le (measurable_fst.add_const _) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add_const _))
  have hm : Measurable (Function.uncurry (coefficient ν d)) := by
    convert ((ht.comp measurable_fst).inv.indicator hd) using 1
    ext p
    by_cases hv : p.2 ∈ interval d p.1 <;> simp [Function.uncurry,coefficient,indicator,hv]
  rw [← lintegral_lintegral_swap (f := coefficient ν d) hm.aemeasurable]
  apply lintegral_congr
  intro x
  have hi : MeasurableSet (interval d x) := measurableSet_Icc
  unfold coefficient
  rw [slice,smul_apply,smul_eq_mul,Measure.restrict_apply hE,
      lintegral_indicator hi,setLIntegral_const,Measure.restrict_apply hi,inter_comm]

/-- Local weight integral.
Apply the square bound on the comparison interval. -/
theorem weight_integral {Q : Set ℝ} (hw : Integrable w ν)
    (hs : Integrable (fun x => w x ^ 2) ν) (hv : 0 < w v)
    (hh : (∫ x in Q, w x ^ 2 ∂ν) ≤ C * w v ^ 2 * ν.real Q) :
    (∫ x in Q, w x ∂ν) ≤ (C+1) * w v * ν.real Q := by
  have h := integral_mono (μ := ν.restrict Q) (hw.integrableOn.mul_const (w v))
    (hs.integrableOn.add (integrable_const (w v ^ 2)))
    (fun x => show w x * w v ≤ w x ^ 2 + w v ^ 2 by nlinarith [sq_nonneg (w x - w v)])
  simp only [Pi.add_apply] at h
  rw [integral_mul_const,integral_add hs.integrableOn (integrable_const _),setIntegral_const,
    smul_eq_mul] at h
  apply le_of_mul_le_mul_right _ hv
  linarith

end Flows.Anosov.Visits.Shift

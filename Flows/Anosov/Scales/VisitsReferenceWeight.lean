module

public import Flows.Anosov.Scales.VisitsWeightRepresentative
public import Flows.Anosov.Visits.VisitsRealWeight

/-! # A measurable weight on the full label line -/

@[expose] public section
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {I J Z : Set ℝ} {γ : ℝ → M} {χ : M → ℝ} {a ε : ℝ}
    {ν σ : Measure ℝ} {τ : ℝ → ℝ → ℝ → ℝ → ℝ}

/-- Reference representative.
Take the maximum with one and use the unit value outside the interval. -/
def referenceWeight (A : Flow M) (χ : M → ℝ) (a : ℝ) (I : Set ℝ) (γ : ℝ → M)
    (ε x : ℝ) := max 1 (I.indicator (realWeight A χ a ε γ) x)

/-- Unit lower bound.
Include labels of infinite deficit. -/
theorem reference_one (x : ℝ) : 1 ≤ referenceWeight A χ a I γ ε x := le_max_left _ _

/-- Finite deficit.
Recover the original real weight at each such point of the interval. -/
theorem reference_finite {x : ℝ} (hx : x ∈ I) (hf : deficit A χ a (γ x) ≠ ∞)
    (he : 0 ≤ ε) :
    referenceWeight A χ a I γ ε x = realWeight A χ a ε γ x := by
  rw [referenceWeight,indicator_of_mem hx]
  apply max_eq_right
  rw [realWeight,weight,ite_eq_right hf,ENNReal.toReal_ofReal (exp_pos _).le]
  exact Real.one_le_exp_iff.mpr (by positivity)

/-- Agreement almost everywhere.
Use finiteness on a full measure subset of the interval. -/
theorem reference_ae (hi : ∀ᵐ x ∂ν, x ∈ I)
    (hf : ∀ᵐ x ∂ν, deficit A χ a (γ x) ≠ ∞) (he : 0 ≤ ε) :
    referenceWeight A χ a I γ ε =ᵐ[ν] realWeight A χ a ε γ := by
  filter_upwards [hi,hf] with x hx hx'
  exact reference_finite hx hx' he

/-- Measurability.
Extend the reference curve measurably before applying the weight. -/
theorem Visit.reference_measurable [MeasurableSpace M] [BorelSpace M]
    (h : Visit χ) (hi : MeasurableSet I) (hc : ContinuousOn γ I) :
    Measurable (referenceWeight A χ a I γ ε) := by
  classical
  let g := I.piecewise γ (fun _ => γ 0)
  have hg : Measurable g := hc.measurable_piecewise continuousOn_const hi
  have hm : Measurable (realWeight A χ a ε g) :=
    ((h.weight_measurable A a ε).comp hg).ennreal_toReal
  have hh : I.indicator (realWeight A χ a ε γ) = I.indicator (realWeight A χ a ε g) := by
    funext x
    by_cases hx : x ∈ I <;> simp [hx,g,realWeight]
  unfold referenceWeight
  rw [hh]
  exact measurable_const.max (hm.indicator hi)

/-- Transfer to the representative.
Use one fixed reference interval at all admissible exponents. -/
theorem Displacements.reference
    (h : Displacements τ I J Z ν σ (fun ε => realWeight A χ a ε γ))
    (hi : ∀ᵐ x ∂ν, x ∈ I) (hf : ∀ᵐ x ∂ν, deficit A χ a (γ x) ≠ ∞) :
    Displacements τ I J Z ν σ (referenceWeight A χ a I γ) :=
  h.congr_weight fun _ he => (reference_ae hi hf he.le).symm

end Flows.Anosov.Visits

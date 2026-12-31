module

public import ErgodicTheory.Suspension.TimeIntervals
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Measure under a return time

The ambient space is the product of the return section with real time.
Restriction to the half-open fibers precedes normalization. No
injectivity of the projection to phase space is needed.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace Flows.Framework.Tower
variable {P M : Type*} [MeasurableSpace P] [MeasurableSpace M]

/-- Region under the roof. Each fiber starts at
time zero and ends just before the next return. -/
def region (r : P → ℝ) : Set (P × ℝ) := {p | p.2 ∈ Ico 0 (r p.1)}

/-- Measurable region. Both endpoint conditions
are measurable even when the roof is unbounded. -/
theorem measurable_region {r : P → ℝ} (hr : Measurable r) : MeasurableSet (region r) :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hr.comp measurable_fst))

/-- Time spent in a set. Hold the point on the
return section fixed and integrate in elapsed time. -/
noncomputable def duration (o : P → ℝ → M) (S : Set M) (r : P → ℝ) (p : P) : ℝ≥0∞ :=
  ∫⁻ s in Ico 0 (r p), S.indicator (fun _ => (1 : ℝ≥0∞)) (o p s)

variable {o : P → ℝ → M} {S : Set M} {r : P → ℝ}

/-- Time section. The duration is the length of the
corresponding section of the restricted preimage. -/
theorem duration_eq (ho : Measurable (Function.uncurry o)) (hS : MeasurableSet S) (p : P) :
    duration o S r p =
      volume (Prod.mk p ⁻¹' (Function.uncurry o ⁻¹' S ∩ region r)) := by
  have hp : Measurable (o p) := ho.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ s in Ico 0 (r p), (o p ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) s) = _
  rw [lintegral_indicator (hp hS), setLIntegral_one, Measure.restrict_apply (hp hS)]
  rfl

/-- Measurability of duration. This allows the base
return to act on time integrals. -/
theorem measurable_duration (ho : Measurable (Function.uncurry o)) (hS : MeasurableSet S)
    (hr : Measurable r) : Measurable (duration o S r) := by
  simp_rw [funext (duration_eq (r := r) ho hS)]
  exact measurable_measure_prodMk_left ((ho hS).inter (measurable_region hr))

omit [MeasurableSpace P] [MeasurableSpace M] in
/-- Duration bound. For a constant time interval the
upper bound is independent of the base point. -/
theorem duration_bound (o : P → ℝ → M) (S : Set M) (t : ℝ) (p : P) :
    duration o S (fun _ => t) p ≤ ENNReal.ofReal t := by
  refine (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun s =>
    indicator_le_self' (fun _ _ => zero_le_one) _).trans ?_
  rw [setLIntegral_one, Real.volume_Ico, sub_zero]

/-- Tower measure. The normalizing integral uses
the measure on the return section. -/
noncomputable def lift (m : Measure P) (r : P → ℝ) : Measure (P × ℝ) :=
  (∫⁻ p, ENNReal.ofReal (r p) ∂m)⁻¹ • (m.prod volume).restrict (region r)

/-- Total mass. Positive finite mean return time
gives mass one. -/
theorem lift_mass (m : Measure P) (hr : Measurable r)
    (h0 : (∫⁻ p, ENNReal.ofReal (r p) ∂m) ≠ 0)
    (hf : (∫⁻ p, ENNReal.ofReal (r p) ∂m) ≠ ⊤) : lift m r univ = 1 := by
  rw [lift, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Measure.prod_apply (measurable_region hr)]
  have h (p : P) : Prod.mk p ⁻¹' region r = Ico 0 (r p) := rfl
  simp_rw [h, Real.volume_Ico, sub_zero]
  exact ENNReal.inv_mul_cancel h0 hf

/-- Projected mass. Compute it by lengths of time
sections, counting all visits to the given set. -/
theorem projected (m : Measure P) (hr : Measurable r) (ho : Measurable (Function.uncurry o))
    (hS : MeasurableSet S) :
    (lift m r).map (Function.uncurry o) S =
      (∫⁻ p, ENNReal.ofReal (r p) ∂m)⁻¹ * ∫⁻ p, duration o S r p ∂m := by
  rw [Measure.map_apply ho hS, lift, smul_apply, smul_eq_mul,
    Measure.restrict_apply (ho hS), Measure.prod_apply ((ho hS).inter (measurable_region hr))]
  exact congrArg _ (lintegral_congr fun p => (duration_eq ho hS p).symm)

end Flows.Framework.Tower

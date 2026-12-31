module

public import Flows.Framework.Plaques.LevelRegular

/-! # Measure on the delays and symbolic pasts -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)
open scoped ENNReal
noncomputable section
local notation "Z" => (X × (ℕ → ι)) × ℝ
open NaturalExtension
variable {f : M → ℝ} {K α L A : ℝ}
local notation "B" => ℕ × (ℕ → ι)

/-- Active labels. Retain only levels
with nonempty height interval. -/
def active : Set B := {b | (b.1 : ℝ) < V.previousTime b.2}

/-- Measurable labels. Compare delay and roof. -/
theorem measurable_active : MeasurableSet V.active :=
  measurableSet_lt ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp measurable_fst)
    (V.measurable_previousTime.comp measurable_snd)

/-- Label measure. Normalize counting measure
times the past marginal on the active labels by the mean stable roof. -/
def labels : Measure B :=
  (ENNReal.ofReal (∫ x, T.B.timeS x ∂T.ν))⁻¹ •
    (Measure.count.prod V.E.m.snd).restrict V.active

/-- Geometric majorant.
Spend half the exponential moment on summability in the delay. -/
theorem delay_integrable {a : ℝ} (ha : 0 < a)
    (h : Integrable (fun y => Real.exp (a * V.previousTime y)) V.E.m.snd) :
    IntegrableOn (fun b : B => Real.exp (a/2 * b.1)) V.active
      (Measure.count.prod V.E.m.snd) := by
  have hi : Integrable (fun i : ℕ => Real.exp (-a/2) ^ i) Measure.count := by
    rw [integrable_count_iff]
    simp only [Real.norm_of_nonneg (pow_nonneg (Real.exp_pos _).le _)]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hm : Measurable (fun b : B => Real.exp (a/2 * b.1)) :=
    (measurable_of_countable (fun i : ℕ => Real.exp (a/2 * i))).comp measurable_fst
  refine (hi.mul_prod h).integrableOn.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem V.measurable_active] with b hb
  change (b.1:ℝ) < V.previousTime b.2 at hb
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_nat_mul,← Real.exp_add,
    Real.exp_le_exp]
  nlinarith

/-- Exponential delay integral.
The stable mean is strictly positive, so the scaling factor is finite. -/
theorem label_moment (ht : T.ExponentialTail) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun b : B => Real.exp (c * b.1)) V.labels := by
  obtain ⟨a,ha,h⟩ := ht
  obtain ⟨h0,_,he⟩ := V.E.mean T.timeS T.integrable T.positive T.lower_ae
  rw [he] at h0
  exact ⟨a/2,by positivity,(V.delay_integrable ha (V.previous_integrable ha h)).smul_measure
    (ENNReal.inv_ne_top.mpr h0)⟩

end
end Realization
end YoungStructure
end Flows.Framework

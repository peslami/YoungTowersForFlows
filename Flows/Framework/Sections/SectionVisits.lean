module

public import Flows.Framework.Sections.SectionWordReturn

/-! # Exponential bounds for missing the return rectangle -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical
noncomputable section
namespace Flows.Framework
variable {S X Y : Type*} [MeasurableSpace S]
open Filter Topology
open scoped ENNReal
variable {μ : Measure S} {f : S → S} {R : Set S} {a c K : ℝ}

/-- Visit bound. Test (Q4) on the first n section
states, including the initial one. -/
def SectionVisits (f : S → S) (μ : Measure S) (R : Set S) (a c K : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    μ {p | (∑ j ∈ Finset.range n, R.indicator (fun _ => (1:ℝ)) (f^[j] p)) < a*n} ≤
      ENNReal.ofReal (K*exp (-c*n))

namespace SectionVisits

/-- No visits. A zero count is below the positive
threshold, without changing the index origin. -/
theorem misses (h : SectionVisits f μ R a c K) (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    μ {p | ∀ j < n, f^[j] p ∉ R} ≤ ENNReal.ofReal (K*exp (-c*n)) := by
  refine (measure_mono ?_).trans (h n hn)
  intro p hp
  change (∑ j ∈ Finset.range n, R.indicator (fun _ => (1:ℝ)) (f^[j] p)) < a*n
  rw [Finset.sum_eq_zero (fun j hj => indicator_of_notMem (hp j (Finset.mem_range.mp hj)) _)]
  exact mul_pos ha (Nat.cast_pos.mpr hn)

/-- Coverage of the section. An orbit missing the
rectangle at every nonnegative index belongs to every finite omission set. -/
theorem hit (h : SectionVisits f μ R a c K) (ha : 0 < a) (hc : 0 < c) :
    ∀ᵐ p ∂μ, ∃ j : ℕ, f^[j] p ∈ R := by
  have ht : Tendsto (fun n : ℕ => K * exp (-c*n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul K
  rw [ae_iff]
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto (by simpa using ENNReal.tendsto_ofReal ht) ?_)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  rw [← neg_mul]
  refine le_trans (measure_mono ?_) (h.misses ha hn)
  intro p hp j _ hj
  exact hp ⟨j,hj⟩

/-- Delayed hit. Skip the initial section point and
apply invariance once. -/
theorem delayed (h : SectionVisits f μ R a c K) (ha : 0 < a)
    (hf : MeasurePreserving f μ μ) (hr : MeasurableSet R) {n : ℕ} (hn : 1 ≤ n) :
    μ {p | ∀ j < n, f^[j+1] p ∉ R} ≤ ENNReal.ofReal (K*exp (-c*n)) := by
  have hm : MeasurableSet {p | ∀ j < n, f^[j] p ∉ R} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (hf.measurable.iterate j hr).compl
  exact (hf.measure_preimage hm.nullMeasurableSet).trans_le (h.misses ha hn)

end SectionVisits
end Flows.Framework

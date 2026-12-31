module

public import Flows.Anosov.Records.RecordsRecover
public import Flows.Anosov.Records.RecordsTogether
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Mean square over stopping intervals -/

@[expose] public section
open MeasureTheory Set Real Filter
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records.Stopping
variable {X I Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} [IsFiniteMeasure ν] {η : Measure Y} [IsFiniteMeasure η]
    (P : Stopping ν I) [Countable I]

/-- Component measure.
Keep one stopping interval and both stable labels. -/
def component (M : ℝ) (η : Measure Y) (i : I) :=
  (((P.arc i).prod (P.arc i)).map (fun p => (p.1,p.2,M))).prod (η.prod η)

omit [IsFiniteMeasure ν] [Countable I] in
/-- Integration by components.
Split the integral over the countable sum. -/
theorem integrate (M : ℝ) {g : (X × X × ℝ) × Y × Y → ℝ}
    (hi : Integrable g ((P.triples M).prod (η.prod η))) :
    HasSum (fun i => (P.weight i).toReal * ∫ p, g p ∂P.component M η i)
      (∫ p, g p ∂(P.triples M).prod (η.prod η)) := by
  rw [triples,Measure.prod_sum_left] at hi ⊢
  have hh := hasSum_integral_measure hi
  simpa only [Measure.prod_smul_left,integral_smul_measure,smul_eq_mul,component] using hh

/-- Real weights.
The component weights sum to one. -/
theorem weights : HasSum (fun i => (P.weight i).toReal) 1 := by
  have h := ENNReal.hasSum_toReal (P.weight_sum.trans_ne ENNReal.one_ne_top)
  have hn : ∀ i, P.weight i ≠ ⊤ :=
    ne_top_of_tsum_ne_top (P.weight_sum.trans_ne ENNReal.one_ne_top)
  rwa [← ENNReal.tsum_toReal_eq hn,P.weight_sum,ENNReal.toReal_one] at h

/-- Mean square.
Combine the component bounds with the inverse power inequality. -/
theorem mean_square (M : ℝ) {s : I → ℝ} {d c b κ : ℝ}
    (hd : 0 < d) (hk : 0 < κ) (hb : 0 < b) (hc : 0 < c)
    (hs : ∀ i, 0 < s i ∧ s i ≤ d)
    (hi : Summable fun i => (P.weight i).toReal * (d/s i)^κ)
    (hu : (∑' i, (P.weight i).toReal * (d/s i)^κ) ≤ b)
    {τ : (X × X × ℝ) × Y × Y → ℝ}
    (ht : Integrable (fun p => τ p ^ 2) ((P.triples M).prod (η.prod η)))
    (hl : ∀ i, c * s i ^ 2 ≤ ∫ p, τ p ^ 2 ∂P.component M η i) :
    c * b^(-(2/κ)) * d^2 ≤ ∫ p, τ p ^ 2 ∂(P.triples M).prod (η.prod η) := by
  have hw (i) : 0 ≤ (P.weight i).toReal := ENNReal.toReal_nonneg
  have ha := P.integrate M ht
  have hh (i) := mul_le_mul_of_nonneg_left (hl i) (hw i)
  have he := ha.summable.of_nonneg_of_le (fun i =>
    mul_nonneg (hw i) (mul_nonneg hc.le (sq_nonneg _))) hh
  exact (weighted_square hw P.weights hd hk hb hc hs hi hu).trans
    ((he.tsum_le_tsum hh ha.summable).trans_eq ha.tsum_eq)

end Flows.Anosov.Records.Stopping
